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

## 8. Pure Computation Task Model and Store Threading

### 8a. Two concerns, two timescales

The framework separates two concerns that operate at different times:

```
SEQUENTIAL SPAWN (coordinator, reference ordering):
  for each task in reference order:
    register VDC slots + signal handles  ← runtime ordering mechanism
    advance_for_spawn (ghost head += 1)  ← ghost records the ordering decision
    distribute WriteFrag from pool       ← ghost tokens for worker-side proof
    submit to thread pool

CONCURRENT EXECUTION (workers, parallel):
  wait_on_prior_handles                  ← block until deps resolved
  body(store)  →  (value, write_data)    ← pure computation
  commit_effects_concurrent(store, frags)← store.apply + ghost fragment commits
  notify_successors                      ← unblock dependents
```

The sequential spawn **is** the reference order — removing it or making it
concurrent breaks the ordering guarantee. In the pessimistic model
(schedule-then-execute), the coordinator processes tasks one-by-one in
reference order, establishing signal chains that enforce that order at
execution time. `advance_for_spawn` records this decision in ghost state.

Only `commit_effects` — the actual runtime store write + ghost fragment
advance — should be concurrent. Multiple workers write disjoint objects to
the store in parallel. The ghost fragment mechanism
(`WriteFrag` + `ObjInvariant`) avoids the `&mut DepState` bottleneck.

In potential optimistic designs (execute-then-commit), there is no sequential
spawn at all — tasks execute speculatively and validate at commit time. The
`commit_effects` exec fn is the same; only the ordering enforcement differs.

### 8b. Ghost commit: registration vs worker time

The two current spawn paths differ in *when* the ghost ordering proof is
constructed:

| | `spawn_task_verified` (Path A) | `spawn_task_verified_concurrent` (Path B) |
|---|---|---|
| Registration ghost | `advance_for_spawn` advances head | distributes `WriteFrag` from pool |
| Worker ghost | none | `commit_effects_concurrent` (fragment commits) |
| Ghost state | `VerifiedRtState` (head, completed_tasks) | `ConcurrentRtState` (invariants, frag_pool) |

Both are valid. Path A proves ordering eagerly at registration; Path B proves
it lazily at worker time via per-object fragments that refine to `advance_head`.

For store integration, both paths add `store.apply()` at worker time (after the
body produces write data). The ghost mechanisms are orthogonal:

- **Path A worker**: `body(store) → store.apply(writes) → notify`
  (ghost ordering already proven at registration)
- **Path B worker**: `body(store) → commit_effects_concurrent(store, frags) → notify`
  (ghost ordering proven here via fragment commits, store.apply bundled in)

### 8c. Task body: pure computation returning writes

Both paths change the task body from an opaque side-effecting closure to a
pure function that reads from the store and returns write data:

```rust
// Before: opaque closure, effects hidden inside
FnOnce() -> T

// After: pure computation, reads and writes are explicit
FnOnce(&StoreHandle<S>) -> (T, Vec<(ObjId, S::Value)>)
```

`invoke_task_body` (the `external_body` wrapper) updates to match:

```rust
#[verifier::external_body]
fn invoke_task_body<S, T: Send + 'static>(
    store: &StoreHandle<S>,
    body: impl FnOnce(&StoreHandle<S>) -> (T, Vec<(ObjId, S::Value)>),
) -> (result: (T, Vec<(ObjId, S::Value)>)) {
    body(store)
}
```

### 8d. Worker lifecycle: Path B (concurrent ghost + store)

This is the primary path for concurrent execution. Extends the current
`run_registered_task_concurrent` with store integration:

```rust
fn run_registered_task_concurrent<S, F, T>(
    store: Arc<StoreHandle<S>>,
    vdc: Arc<TrustedVdc>,
    task_id: u64,
    obj_versions: Vec<(ObjId, SeqNum)>,
    exec_bundle: VerifiedRtExecHandleBundle,
    Ghost(task_invariants): Ghost<Map<ObjId, ObjInvariant>>,
    Tracked(initial_frags): Tracked<Map<ObjId, WriteFrag>>,
    body: F,
) -> (value: T)
    requires /* same as current */
{
    let VerifiedRtExecHandleBundle { prior_handles, next_handles } = exec_bundle;
    wait_on_prior_handles_untyped(&prior_handles);

    if prior_handles.len() > 0 {
        vdc.remove_prior(&obj_versions);
    }

    // ── pure computation ──
    let (value, write_data) = invoke_task_body(&store, body);

    // ── materialize ghost tokens (unchanged) ──
    let tracked frag_seq = materialize_task_write_frags_rec(
        obj_versions@, task_invariants, initial_frags);
    let tracked invariant_seq = materialize_task_invariant_seq(
        obj_versions@, task_invariants);
    let frags = WriteFragList { len: obj_versions.len(), frags: Tracked(frag_seq) };
    // ... proof obligations same as current ...

    // ── commit: store.apply + ghost fragment advances ──
    let _advanced = commit_effects_concurrent(
        &store, task_id, &write_data,
        Tracked(invariant_seq), frags);

    notify_successors_untyped(&next_handles);
    value
}
```

Changes from current `run_registered_task_concurrent`:

1. `store: Arc<StoreHandle<S>>` — shared across workers (Arc, like TrustedVdc)
1. `body` returns `(T, Vec<(ObjId, S::Value)>)` — writes are explicit
1. `commit_effects_concurrent` receives `&store` and `&write_data`

### 8e. Worker lifecycle: Path A (registration ghost + store only)

The simpler path where ghost ordering was already proven at registration.
Worker just applies runtime effects:

```rust
fn run_registered_task<S, F, T>(
    store: Arc<StoreHandle<S>>,
    vdc: Arc<TrustedVdc>,
    task_id: u64,
    obj_versions: Vec<(ObjId, SeqNum)>,
    exec_bundle: VerifiedRtExecHandleBundle,
    body: F,
) -> (value: T)
    requires vdc.well_formed(),
{
    let VerifiedRtExecHandleBundle { prior_handles, next_handles } = exec_bundle;
    wait_on_prior_handles_untyped(&prior_handles);

    if prior_handles.len() > 0 {
        vdc.remove_prior(&obj_versions);
    }

    // ── pure computation ──
    let (value, write_data) = invoke_task_body(&store, body);

    // ── runtime store write only (ghost was done at registration) ──
    store.apply(task_id, &write_data);

    notify_successors_untyped(&next_handles);
    value
}
```

No ghost state at worker time — `advance_for_spawn` already proved the
ordering at registration. The worker's job is purely runtime: execute the
body and apply effects to the store.

### 8f. Spawn APIs

Both spawn APIs gain a `store` parameter. The coordinator passes `Arc::clone`
into the `pool.submit` closure (same pattern as `Arc<TrustedVdc>`):

```rust
// Path A: sequential ghost at registration, store.apply at worker
pub fn spawn_task_verified<S, F, T>(
    pool: &TrustedPool,
    store: Arc<StoreHandle<S>>,
    vdc: Arc<TrustedVdc>,
    task_spec: TaskSpec,
    task_id: TaskId,
    Tracked(rt_state): Tracked<&mut VerifiedRtState>,
    body: F,
) -> PoolHandle<T>
    requires /* same as current */
    ensures  rt_state.head == advance_head(...)  // ghost head advances at registration
{
    let exec_bundle = register_task_with_rt_state(&vdc, &task_spec, task_id, Tracked(rt_state));
    let obj_versions = task_spec.into_vec();
    let store_clone = store.clone();
    pool.submit(move ||
        run_registered_task(store_clone, vdc, task_id, obj_versions, exec_bundle, body))
}

// Path B: fragment distribution at registration, ghost + store at worker
pub fn spawn_task_verified_concurrent<S, F, T>(
    pool: &TrustedPool,
    store: Arc<StoreHandle<S>>,
    vdc: Arc<TrustedVdc>,
    task_spec: TaskSpec,
    task_id: TaskId,
    Tracked(vdc_state): Tracked<&mut TrustedVdcState>,
    Tracked(conc_state): Tracked<&mut ConcurrentRtState>,
    body: F,
) -> PoolHandle<T>
    requires /* same as current */
{
    let ConcurrentTaskRegistration { exec_bundle, task_invariants, initial_frags }
        = register_task_concurrent(&vdc, &task_spec, task_id,
            Tracked(vdc_state), Tracked(conc_state));
    let obj_versions = task_spec.into_vec();
    let store_clone = store.clone();
    pool.submit(move ||
        run_registered_task_concurrent(store_clone, vdc, task_id, obj_versions,
            exec_bundle, task_invariants, initial_frags, body))
}
```

### 8g. Architecture summary

```
┌──────────────────────────────────────────────────────────────────┐
│  Coordinator (sequential — IS the reference order)               │
│                                                                  │
│  Path A:                          Path B:                        │
│    register_task_with_rt_state      register_task_concurrent     │
│    advance_for_spawn (ghost)        distribute frags (ghost)     │
│    VerifiedRtState                  ConcurrentRtState            │
├──────────────────────────────────────────────────────────────────┤
│  Workers (concurrent — parallel execution)                       │
│                                                                  │
│  Path A:                          Path B:                        │
│    wait → body(store)               wait → body(store)           │
│    → store.apply (runtime only)     → commit_effects_concurrent  │
│    → notify                           (store.apply + ghost frags)│
│                                     → notify                     │
├──────────────────────────────────────────────────────────────────┤
│  Store (user-provided, trusted)                                  │
│                                                                  │
│  StoreHandle<S>  ← external_body wrapper                         │
│    CommitStore trait  ← user implements (InMemoryStore, DB, etc.) │
└──────────────────────────────────────────────────────────────────┘
```

Both paths share:

- Sequential coordinator spawn (reference ordering)
- Pure computation task body: `FnOnce(&StoreHandle<S>) -> (T, writes)`
- `store.apply()` at worker time
- Same `CommitStore` trait and `StoreHandle` wrapper

They differ only in ghost mechanism (when/how the ordering proof is
constructed), which is invisible at runtime.

### 8h. Verus constraint: external trait bounds

Verus cannot use `#[verifier::external]` traits as generic bounds inside
`verus!{}` blocks. Two options:

**Option 1: Concrete StoreHandle (no generic S)**

```rust
#[verifier::external_body]
pub struct StoreHandle {
    inner: Box<dyn CommitStore<Value = Vec<u8>>>,
}
```

All Verus code sees `StoreHandle` as a concrete opaque type. The `CommitStore`
trait and generics live entirely in external Rust code. Simplest for Verus.

**Option 2: Generic StoreHandle with external impl**

```rust
#[verifier::external_body]
#[verifier::reject_recursive_types(S)]
pub struct StoreHandle<S> { inner: S }

verus! {
impl<S> StoreHandle<S> {
    #[verifier::external_body]
    pub fn apply(&self, task_id: u64, writes: &Vec<(ObjId, Vec<u8>)>) { ... }
}
}

#[verifier::external]
impl<S: CommitStore> StoreHandle<S> { ... }
```

Verus sees `StoreHandle<S>` as a generic opaque type. The `CommitStore` bound
only appears in `#[verifier::external]` impl blocks. Option 2 is preferred for
type safety; Option 1 is the fallback.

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

Boundary-layer change only. No lifecycle refactoring.

Deliverables:

- `framework/store.rs`: `CommitStore` trait, `StoreHandle<S>` wrapper, `write_data_objs` spec
- `framework/boundary.rs`: rename `commit_effects` → `commit_effects_ghost`,
  add `commit_effects` exec fn (calls `store.apply` + `commit_effects_ghost`)
- `framework/concurrent_boundary.rs`: rename `commit_effects_concurrent` →
  `commit_effects_concurrent_ghost`, add `commit_effects_concurrent` exec fn
  (calls `store.apply` + ghost loop)
- Update all internal callers (protocol.rs, task.rs) to use new names

### Phase 2: Store threading + pure computation model

Thread `StoreHandle` through both spawn paths and change the task body to a
pure computation. Both paths stay — they differ in ghost mechanism, not in
store integration.

**Step 2a: StoreHandle threading**

- Add `store: Arc<StoreHandle<S>>` to both `spawn_task_verified` and
  `spawn_task_verified_concurrent`
- Pass `Arc::clone(&store)` into `pool.submit` closure (same pattern as `Arc<TrustedVdc>`)
- Add `store` to both `run_registered_task` and `run_registered_task_concurrent`
- Existing body still works — store parameter available but unused at first

**Step 2b: Pure computation body**

- Change body signature: `FnOnce() -> T` → `FnOnce(&StoreHandle<S>) -> (T, Vec<(ObjId, V)>)`
- Update `invoke_task_body` external_body wrapper to pass `&store` and return
  `(T, writes)`
- Path A worker: extract `write_data`, call `store.apply(task_id, &write_data)`
  (runtime only, ghost was done at registration)
- Path B worker: extract `write_data`, pass to `commit_effects_concurrent`
  alongside ghost fragments (runtime + ghost)

**Step 2c: InMemoryStore sample**

- `verified_rt/store.rs`: `InMemoryStore<V>` backed by `DashMap<ObjId, V>`
- Update integration tests and benchmarks to construct `InMemoryStore` + `StoreHandle`

**Step 2d: Detached spawn variant**

- Update `spawn_task_verified_detached` with store parameter and pure
  computation body (same pattern as Step 2a/2b for the Path A worker)

### Phase 3 (deferred): Extensions

- Signal trust reduction — model `VerifiedNotify` as `AtomicInvariant<Option<WriteFrag>>`
- Verified store specs — optional `spec fn apply_spec` on `CommitStore` for
  users who want to verify their store implementation against the ghost model
- Optimistic concurrency control: execute-then-commit strategy where tasks
  execute speculatively and validate at commit time (no sequential spawn,
  same `commit_effects` exec fn)
