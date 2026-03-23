# Concurrent `commit_effects` as a Store-Integrated Exec API

Date: 2026-03-18 (updated 2026-03-23)

## 1. Problem

`commit_effects` (`framework/boundary.rs`) is a `proof fn` that advances ghost
version tracking. But design.tex §39-50 defines it as `exec fn commit_effects(&self, ...)`,
an operation on a runtime object (the store). Two gaps need closing:

1. **Concurrency**: The `proof fn` takes `&mut DepState` — a single mutable
   ghost reference. Workers writing disjoint objects should commit independently.
1. **Store integration**: The framework tracks ordering but provides no runtime
   effect interface. Users have no structured way to apply actual writes (DB,
   KVS) at the verified commit point.

We solve both: `commit_effects` becomes an **exec fn** that applies writes to a
user-provided `CommitStore` (runtime, trusted) and advances ghost state (ghost,
verified) in a single call. The concurrent variant uses PoWER's per-key
authority split for ghost independence while batching the runtime store call.

## 2. Architecture

```
Sequential (boundary.rs)             Concurrent (concurrent_boundary.rs)
────────────────────────             ───────────────────────────────────
Coordinator holds &mut DepState      Workers hold per-object WriteFrag
store.apply + ghost head[A] += 1     store.apply(batch) +
store.apply + ghost head[B] += 1       commit_one(inv_A, frag_A)
  (serialized)                          commit_one(inv_B, frag_B)
                                        (ghost: parallel, no shared &mut)
                                        (runtime: one batch store.apply)
```

Correctness: `lemma_advance_head_commutes` (already proved) shows disjoint
write sets commute. Store batching is order-independent for disjoint objects.

## 3. CommitStore Trait and StoreHandle

Users provide a `CommitStore` implementation for their storage backend. The
framework wraps it in a `StoreHandle` for Verus visibility, following the same
pattern as `VerifiedNotify` (Mutex+Condvar) and `VerifiedVdc` (DashMap).

```rust
/// User-implemented trait. Regular Rust — defined outside verus! block.
/// The framework guarantees apply() is called in dependency-consistent order.
pub trait CommitStore: Send + Sync {
    type Value: Send;

    /// Apply a task's write effects to the store.
    /// Called exactly once per task, after all deps resolved, before
    /// successors are notified.
    fn store_apply(&self, task_id: u64, writes: &[(ObjId, Self::Value)]);

    /// Read an object's current value from the store.
    fn store_read(&self, obj: &ObjId) -> Option<Self::Value>;
}
```

```rust
/// Verus-visible wrapper. external_body struct — Verus sees the type,
/// trusts the runtime, same as VerifiedNotify/VerifiedVdc.
#[verifier::external_body]
#[verifier::reject_recursive_types(S)]
pub struct StoreHandle<S: CommitStore> {
    inner: S,
}

verus! {

impl<S: CommitStore> StoreHandle<S> {
    #[verifier::external_body]
    pub fn new(store: S) -> (h: Self) { StoreHandle { inner: store } }

    /// Trusted: delegates to CommitStore::store_apply.
    #[verifier::external_body]
    pub fn apply(&self, task_id: u64, writes: &Vec<(ObjId, S::Value)>) { ... }

    /// Trusted: delegates to CommitStore::store_read.
    #[verifier::external_body]
    pub fn read(&self, obj: &ObjId) -> (result: Option<S::Value>) { ... }
}

} // verus!
```

The `StoreHandle` methods are `external_body` — Verus verifies callers' ghost
obligations but trusts the store implementation. This is the single new trust
surface: the framework guarantees *when* the store is called (deterministic
order) but not *what* the store does.

## 4. Per-Object Ghost Types (unchanged)

Three types from PoWER's per-key authority pattern. These remain purely ghost
and are unchanged from the initial design.

```rust
/// Authoritative version inside the per-object invariant.
pub tracked struct ObjVersionInner {
    pub tracked auth: GhostVarAuth<SeqNum>,
}

/// Invariant predicate: auth is well-located and version >= INITIAL_VERSION.
pub struct ObjVersionPred;
impl InvariantPredicate<(ObjId, int), ObjVersionInner> for ObjVersionPred {
    open spec fn inv(key: (ObjId, int), inner: ObjVersionInner) -> bool {
        inner.auth.id() == key.1 && inner.auth@.value >= INITIAL_VERSION
    }
}

pub type ObjInvariant = AtomicInvariant<(ObjId, int), ObjVersionInner, ObjVersionPred>;

/// Fragment carried by a task for one written object.
pub tracked struct WriteFrag {
    pub ghost obj: ObjId,
    pub ghost auth_id: int,
    pub tracked frag: GhostVar<SeqNum>,
}
```

## 5. Ghost Core: `commit_effects_ghost` (renamed)

The existing `proof fn commit_effects` is renamed to `commit_effects_ghost` —
it becomes the internal ghost helper. All existing lemmas and refinement proofs
reference this function and are unchanged.

```rust
/// Ghost ordering contract. Consumes Permit, advances DepState.
/// Previously named commit_effects — renamed to make room for the exec fn.
pub proof fn commit_effects_ghost(
    tracked dep_state: &mut DepState,
    tracked permit: Permit,
)
    requires
        all_deps_resolved(*old(dep_state), permit),
        !old(dep_state).completed_tasks.contains(permit.task_id),
        forall|obj: ObjId|
            permit.writes.contains(obj) && old(dep_state).head.contains_key(obj)
            ==> old(dep_state).head[obj].value < u64::MAX,
    ensures
        dep_state.head == advance_head(old(dep_state).head, permit.writes),
        dep_state.completed_tasks == old(dep_state).completed_tasks.insert(permit.task_id),
{ /* body unchanged */ }
```

## 6. Sequential Exec API: `commit_effects`

The unified exec fn. One call does both the runtime store write and the ghost
state advancement.

```rust
/// Spec helper: project ObjIds from runtime write data.
pub open spec fn write_data_objs<V>(writes: Seq<(ObjId, V)>) -> Set<ObjId> {
    Set::new(|obj: ObjId| exists|i: int|
        0 <= i < writes.len() && writes[i].0 == obj)
}

/// The central boundary operation — exec fn.
///
/// Runtime: applies writes to the store (trusted, external_body).
/// Ghost: advances DepState via commit_effects_ghost (verified).
///
/// Matches design.tex §39-50: exec fn with ghost contract.
pub fn commit_effects<S: CommitStore>(
    store: &StoreHandle<S>,
    task_id: u64,
    writes: &Vec<(ObjId, S::Value)>,
    Tracked(dep_state): Tracked<&mut DepState>,
    Tracked(permit): Tracked<Permit>,
)
    requires
        all_deps_resolved(*old(dep_state), permit),
        !old(dep_state).completed_tasks.contains(permit.task_id),
        permit.task_id == task_id,
        // Link: runtime writes match ghost write set
        write_data_objs(writes@) == permit.writes,
        forall|obj: ObjId|
            permit.writes.contains(obj)
            && old(dep_state).head.contains_key(obj)
            ==> old(dep_state).head[obj].value < u64::MAX,
    ensures
        dep_state.head == advance_head(old(dep_state).head, permit.writes),
        dep_state.completed_tasks
            == old(dep_state).completed_tasks.insert(permit.task_id),
{
    // ── runtime (trusted) ──
    store.apply(task_id, writes);

    // ── ghost (verified) ──
    proof {
        commit_effects_ghost(dep_state, permit);
    }
}
```

Key properties:

- **exec fn** — workers call this from exec code, matching design.tex
- `store.apply()` is `external_body` — Verus trusts the body, verifies the caller
- `commit_effects_ghost()` in `proof {}` block — fully verified, erased at runtime
- `write_data_objs(writes@) == permit.writes` — framework verifies runtime writes
  match the ghost Permit's authorized write set
- Two trust levels in one call: ordering verified, store trusted

## 7. Concurrent Exec API: `commit_one` + `commit_effects_concurrent`

`commit_one` remains a ghost-only per-object advance (unchanged from the
existing implementation). The concurrent exec entry point adds the store call.

### 7a. `commit_one` (unchanged)

```rust
/// Per-object ghost version advance. Opens one AtomicInvariant, does
/// agree + update on the GhostVar authority.
pub fn commit_one(
    Tracked(inv): Tracked<&ObjInvariant>,
    Tracked(write_frag): Tracked<WriteFrag>,
) -> (result: Tracked<WriteFrag>)
    requires
        write_frag.wf(),
        write_frag.obj == inv.constant().0,
        write_frag.auth_id == inv.constant().1,
        write_frag.version().value < u64::MAX,
    ensures
        result@.wf(),
        result@.obj == write_frag.obj,
        result@.auth_id == write_frag.auth_id,
        result@.version() == write_frag.version().next_spec(),
{
    let Tracked(credit) = create_open_invariant_credit();
    let tracked WriteFrag { obj, auth_id, frag } = write_frag;
    let tracked mut frag = frag;
    proof {
        open_atomic_invariant_in_proof!(credit => inv => inner => {
            inner.auth.agree(&frag);
            inner.auth.update(&mut frag, frag@.next_spec());
        });
    }
    Tracked(WriteFrag { obj, auth_id, frag })
}
```

### 7b. `commit_effects_concurrent` (store-integrated)

The concurrent entry point batches the runtime store call, then runs per-object
ghost commits independently.

```rust
/// Concurrent commit: batch store apply + independent per-object ghost advances.
///
/// Runtime: one store.apply() call for the entire write set (trusted).
/// Ghost: per-object commit_one loop (verified, same as before).
pub fn commit_effects_concurrent<S: CommitStore>(
    store: &StoreHandle<S>,
    task_id: u64,
    writes: &Vec<(ObjId, S::Value)>,
    Tracked(invariants): Tracked<Seq<ObjInvariant>>,
    frags: WriteFragList,
) -> (result: WriteFragList)
    requires
        frags.wf(),
        frags.no_overflow(),
        write_frags_match_invariants(invariants, frags),
    ensures
        result.wf(),
        result.len == frags.len,
        result.objs() == frags.objs(),
        forall|obj: ObjId|
            frags.objs().contains(obj) ==> result.versions().contains_key(obj)
                && result.versions()[obj] == frags.versions()[obj].next_spec(),
{
    // ── runtime (trusted, one batch call) ──
    store.apply(task_id, writes);

    // ── ghost (verified, per-object loop) ──
    commit_effects_concurrent_ghost(Tracked(invariants), frags)
}
```

`commit_effects_concurrent_ghost` is the existing recursive `commit_effects_concurrent`
implementation (loop of `commit_one` calls), renamed to distinguish ghost from
the store-integrated wrapper.

Runtime gets one batch call. Ghost proof splits per-object. They compose
independently — the store doesn't know about fragments, the fragments don't
know about the store.

## 8. Pure Computation Task Model

With the store explicit, the task body becomes a pure computation that receives
inputs and returns a value plus write data:

```rust
/// Task body: pure computation.
/// Reads come from the store. Writes are returned for commit_effects.
type TaskBody<S, T> = Box<dyn FnOnce(&StoreHandle<S>) -> (T, Vec<(ObjId, S::Value)>) + Send>;
```

### Worker lifecycle (sequential path)

```rust
fn worker_lifecycle<S: CommitStore>(
    store: &StoreHandle<S>,
    task_id: u64,
    exec_bundle: ExecHandleBundle,
    body: impl FnOnce(&StoreHandle<S>) -> (T, Vec<(ObjId, S::Value)>),
    Tracked(dep_state): Tracked<&mut DepState>,
    Tracked(permit): Tracked<Permit>,
) -> T {
    wait_on_prior_handles(&exec_bundle.prior_handles);

    let (value, write_data) = body(store);             // pure computation

    commit_effects(store, task_id, &write_data,        // unified exec fn:
        Tracked(dep_state), Tracked(permit));           //   store.apply + ghost advance

    notify_successors(&exec_bundle.next_handles);
    value
}
```

### Worker lifecycle (concurrent path)

```rust
fn concurrent_worker_lifecycle<S: CommitStore>(
    store: &StoreHandle<S>,
    task_id: u64,
    exec_bundle: ExecHandleBundle,
    body: impl FnOnce(&StoreHandle<S>) -> (T, Vec<(ObjId, S::Value)>),
    Tracked(invariants): Tracked<Seq<ObjInvariant>>,
    frags: WriteFragList,
) -> (T, WriteFragList) {
    wait_on_prior_handles(&exec_bundle.prior_handles);

    let (value, write_data) = body(store);             // pure computation

    let advanced = commit_effects_concurrent(           // unified exec fn:
        store, task_id, &write_data,                    //   store.apply (batch)
        Tracked(invariants), frags);                    //   + per-object ghost commits

    notify_successors(&exec_bundle.next_handles);
    (value, advanced)
}
```

Both paths: `store.read()` → pure computation → `commit_effects` (store +
ghost) → signal. The difference is only in the ghost mechanism (single
`DepState` vs per-object fragments).

## 9. InMemoryStore: Sample Implementation

`verified_rt` provides a concrete `CommitStore` backed by `DashMap`:

```rust
/// In-memory store for testing and as a reference implementation.
/// Uses DashMap for concurrent access (already a trusted dependency).
pub struct InMemoryStore<V: Clone + Send + Sync> {
    data: DashMap<ObjId, V>,
}

impl<V: Clone + Send + Sync> CommitStore for InMemoryStore<V> {
    type Value = V;

    fn store_apply(&self, _task_id: u64, writes: &[(ObjId, V)]) {
        for (obj, val) in writes {
            self.data.insert(*obj, val.clone());
        }
    }

    fn store_read(&self, obj: &ObjId) -> Option<V> {
        self.data.get(obj).map(|v| v.clone())
    }
}
```

Users can substitute RocksDB, a real database, etc. by implementing
`CommitStore`.

## 10. Refinement (unchanged)

The refinement proof connects concurrent fragment advances to sequential
`advance_head`:

```rust
proof fn lemma_advance_write_frags_refines_head(frags: WriteFragList)
    requires frags.wf(), frags.no_overflow(),
    ensures
        advance_write_frag_versions(frags) == advance_head(frags.versions(), frags.objs()),
```

This lemma + `lemma_advance_head_commutes` proves any interleaving of
concurrent `commit_one` calls produces the same ghost state as sequential
`commit_effects_ghost` in reference order.

The store layer is orthogonal to refinement: store.apply() is called once per
task regardless of sequential vs concurrent ghost path. The refinement proof
covers the ghost ordering; the store is trusted.

## 11. Trust Surface

| Item | Trust | Notes |
|------|-------|-------|
| `commit_effects_ghost` | **Verified** | Ghost ordering contract (renamed from `commit_effects`) |
| `commit_one` | **Verified** | Per-object invariant open + agree + update |
| `commit_effects_concurrent_ghost` | **Verified** | Loop of `commit_one` |
| `lemma_advance_write_frags_refines_head` | **Verified** | Refinement |
| `commit_effects` (exec) | **Verified** | Calls trusted `store.apply` + verified `commit_effects_ghost` |
| `commit_effects_concurrent` (exec) | **Verified** | Calls trusted `store.apply` + verified ghost loop |
| `StoreHandle.apply` | **Trusted** | `external_body`, delegates to `CommitStore` trait |
| `StoreHandle.read` | **Trusted** | `external_body`, delegates to `CommitStore` trait |
| Signal fragment transfer | **Trusted** | Existing `VerifiedNotify` `external_body` |

The store is the only new trusted component, following the same pattern as
existing trusted substrate (DashMap, crossbeam-channel, Mutex+Condvar).

## 12. What's Pruned (vs. previous overdesign)

| Removed | Reason |
|---------|--------|
| `DependencyLinearizer` trait, `NoopLinearizer` | One call site, premature genericity |
| `CompletionList<C>`, `ConcurrentCommitResult<C>` | Existed only for linearizer |
| `ConcurrentPermit` | Translation layer duplicating `Permit` metadata |
| `ObjAuthorityList`, `OpenInvariantCreditList` | Internal to exec fn |
| `concurrent_commit_and_prove` | Re-introduces global serialization |
| `ConcurrentCommitProof`, bridge specs | Witness struct repackaging existing data |

## 13. PoWER Mapping

| PoWER pattern | Our adaptation |
|---------------|----------------|
| `GhostVar`/`GhostVarAuth` split | `WriteFrag` (frag) + `ObjVersionInner` (auth in invariant) |
| Exec API with ghost contract | `commit_effects` / `commit_effects_concurrent` (exec fn) |
| `OpenInvariantCredit` bridge | Created inside `commit_one` — internal |
| `only_key_matters` isolation | `lemma_advance_head_commutes` (existing) |
| Key-value store | `CommitStore` trait + `StoreHandle` wrapper |
| `OpPerm` + `tracked_unwrap` | Deferred: signal trust reduction |

## 14. Implementation Plan

### Phase 1: Store trait + exec commit API

Deliverables:

- `framework/store.rs`: `CommitStore` trait, `StoreHandle<S>` wrapper, `write_data_objs` spec
- `framework/boundary.rs`: rename `commit_effects` → `commit_effects_ghost`,
  add `commit_effects` exec fn (calls `store.apply` + `commit_effects_ghost`)
- `framework/concurrent_boundary.rs`: rename `commit_effects_concurrent` →
  `commit_effects_concurrent_ghost`, add `commit_effects_concurrent` exec fn
  (calls `store.apply` + ghost loop)
- Update all internal callers (protocol.rs, task.rs) to use new names

### Phase 2: Pure computation task model

Deliverables:

- Update task body signature: `FnOnce(&StoreHandle<S>) -> (T, Vec<(ObjId, S::Value)>)`
- `verified_rt/store.rs`: `InMemoryStore<V>` backed by DashMap
- Update `spawn_task_verified` / `run_registered_task` to thread `StoreHandle`
  through lifecycle and call `commit_effects` / `commit_effects_concurrent`

### Phase 3 (deferred): Extensions

- Signal trust reduction — model `VerifiedNotify` as `AtomicInvariant<Option<WriteFrag>>`
- Verified store specs — optional `spec fn apply_spec` on `CommitStore` for
  users who want to verify their store implementation against the ghost model
