# Concurrent `commit_effects` as a Store-Integrated Exec API

Date: 2026-03-18 (updated 2026-03-24)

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
Coordinator holds &mut DepState      Workers hold per-object WritePermit
store.apply + ghost head[A] += 1     store.apply(batch) +
store.apply + ghost head[B] += 1       commit_one(inv_A, permit_A)
  (serialized)                          commit_one(inv_B, permit_B)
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

/// Write permit carried by a task for one written object.
pub tracked struct WritePermit {
    pub ghost obj: ObjId,
    pub ghost auth_id: int,
    pub tracked ghost_var: GhostVar<SeqNum>,
}
```

## 5. Ghost Core: `commit_effects_ghost` (renamed)

The existing `proof fn commit_effects` is renamed to `commit_effects_ghost` —
it becomes the internal ghost helper. All existing lemmas and refinement proofs
reference this function and are unchanged.

```rust
/// Ghost ordering contract. Consumes TaskPermit, advances DepState.
/// Previously named commit_effects — renamed to make room for the exec fn.
pub proof fn commit_effects_ghost(
    tracked dep_state: &mut DepState,
    tracked permit: TaskPermit,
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
    Tracked(permit): Tracked<TaskPermit>,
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
  match the ghost TaskPermit's authorized write set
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
    Tracked(write_permit): Tracked<WritePermit>,
) -> (result: Tracked<WritePermit>)
    requires
        write_permit.wf(),
        write_permit.obj == inv.constant().0,
        write_permit.auth_id == inv.constant().1,
        write_permit.version().value < u64::MAX,
    ensures
        result@.wf(),
        result@.obj == write_permit.obj,
        result@.auth_id == write_permit.auth_id,
        result@.version() == write_permit.version().next_spec(),
{
    let Tracked(credit) = create_open_invariant_credit();
    let tracked WritePermit { obj, auth_id, ghost_var } = write_permit;
    let tracked mut ghost_var = ghost_var;
    proof {
        open_atomic_invariant_in_proof!(credit => inv => inner => {
            inner.auth.agree(&ghost_var);
            inner.auth.update(&mut ghost_var, ghost_var@.next_spec());
        });
    }
    Tracked(WritePermit { obj, auth_id, ghost_var })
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
    permits: WritePermitList,
) -> (result: WritePermitList)
    requires
        permits.wf(),
        permits.no_overflow(),
        write_permits_match_invariants(invariants, permits),
    ensures
        result.wf(),
        result.len == permits.len,
        result.objs() == permits.objs(),
        forall|obj: ObjId|
            permits.objs().contains(obj) ==> result.versions().contains_key(obj)
                && result.versions()[obj] == permits.versions()[obj].next_spec(),
{
    // ── runtime (trusted, one batch call) ──
    store.apply(task_id, writes);

    // ── ghost (verified, per-object loop) ──
    commit_effects_concurrent_ghost(Tracked(invariants), permits)
}
```

`commit_effects_concurrent_ghost` is the existing recursive `commit_effects_concurrent`
implementation (loop of `commit_one` calls), renamed to distinguish ghost from
the store-integrated wrapper.

Runtime gets one batch call. Ghost proof splits per-object. They compose
independently — the store doesn't know about write permits, the write permits don't
know about the store.

## 8. Pure Computation Task Model and Store Threading

### 8a. Two concerns, two timescales

The framework separates two concerns that operate at different times:

```
SEQUENTIAL SPAWN (coordinator, reference ordering):
  for each task in reference order:
    register VDC slots + signal handles  ← runtime ordering mechanism
    advance_for_spawn (ghost head += 1)  ← ghost records the ordering decision
    distribute WritePermit from pool       ← ghost tokens for worker-side proof
    submit to thread pool

CONCURRENT EXECUTION (workers, parallel):
  wait_on_prior_handles                  ← block until deps resolved
  body(store)  →  (value, write_data)    ← pure computation
  commit_effects_concurrent(store, permits)← store.apply + ghost write permit commits
  notify_successors                      ← unblock dependents
```

The sequential spawn **is** the reference order — removing it or making it
concurrent breaks the ordering guarantee. In the pessimistic model
(schedule-then-execute), the coordinator processes tasks one-by-one in
reference order, establishing signal chains that enforce that order at
execution time. `advance_for_spawn` records this decision in ghost state.

Only `commit_effects` — the actual runtime store write + ghost write permit
advance — should be concurrent. Multiple workers write disjoint objects to
the store in parallel. The ghost write permit mechanism
(`WritePermit` + `ObjInvariant`) avoids the `&mut DepState` bottleneck.

In potential optimistic designs (execute-then-commit), there is no sequential
spawn at all — tasks execute speculatively and validate at commit time. The
`commit_effects` exec fn is the same; only the ordering enforcement differs.

### 8b. Ghost commit at worker time (zero runtime cost)

The concurrent spawn path proves ordering lazily at worker time via per-object
write permits that refine to `advance_head`:

| | `spawn_task_verified_concurrent` |
|---|---|
| Registration ghost | distributes `WritePermit` from `ConcurrentRtState.write_permit_pool` |
| Worker ghost | `commit_effects_concurrent` (write permit commits) |
| Ghost state | `ConcurrentRtState` (invariants, write_permit_pool) |

The worker calls `commit_effects_concurrent(store, permits)` which bundles
`store.apply()` (runtime writes) with per-object ghost write permit advancement.

All ghost state (`Tracked<>`, `WritePermit`, `ObjInvariant`) is erased at
runtime. The pool closure captures one extra `usize` (the `WritePermitList.len`
field); everything else is zero-sized. The exec code path is identical to a
non-verified runtime — the proof structure is purely additive.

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

### 8d. Worker lifecycle (concurrent ghost + store)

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
    Tracked(initial_permits): Tracked<Map<ObjId, WritePermit>>,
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

    // ── materialize task-local ghost tokens after predecessor waits ──
    let tracked permit_seq = materialize_task_write_permits_from_waited_handles(
        obj_versions@, task_invariants, initial_permits, &prior_handles);
    let tracked invariant_seq = materialize_task_invariant_seq(
        obj_versions@, task_invariants);
    let permits = WritePermitList { len: obj_versions.len(), permits: Tracked(permit_seq) };
    // ... proof obligations same as current ...

    // ── commit: store.apply + ghost write permit advances ──
    let advanced = commit_effects_concurrent(
        &store, task_id, &write_data,
        Tracked(invariant_seq), permits);

    notify_successors_with_permits(&next_handles, advanced);
    value
}
```

Changes from current `run_registered_task_concurrent`:

1. `store: Arc<StoreHandle<S>>` — shared across workers (Arc, like TrustedVdc)
1. `body` returns `(T, Vec<(ObjId, S::Value)>)` — writes are explicit
1. `commit_effects_concurrent` receives `&store` and `&write_data`

### 8e. Spawn APIs

The spawn API takes a `store` parameter. The coordinator passes `Arc::clone`
into the `pool.submit` closure (same pattern as `Arc<TrustedVdc>`):

```rust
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
    let ConcurrentTaskRegistration { exec_bundle, task_invariants, initial_permits }
        = register_task_concurrent(&vdc, &task_spec, task_id,
            Tracked(vdc_state), Tracked(conc_state));
    let obj_versions = task_spec.into_vec();
    let store_clone = store.clone();
    pool.submit(move ||
        run_registered_task_concurrent(store_clone, vdc, task_id, obj_versions,
            exec_bundle, task_invariants, initial_permits, body))
}
```

### 8f. Write permit distribution: runtime-owned bundle construction

The coordinator distributes per-object `WritePermit` tokens from
`ConcurrentRtState.write_permit_pool` at spawn time. A constraint: the coordinator
can't give T2 a write permit for object A if T1 hasn't committed yet (T1 holds
the current write permit). Two approaches exist:

- **Eager distribution:** Pre-create write permits for ALL versions at init time
  (one per task in the reference schedule). Works when the full schedule is
  known upfront.
- **Runtime-owned bundle construction:** the worker waits on predecessor slots,
  then a trusted runtime shell materializes the exact task-local
  `WritePermit` bundle from `initial_permits` plus those waited slots. After
  `commit_effects_concurrent`, the advanced bundle is handed to successor
  slots by `notify_successors_with_permits`.

For `verified_rt` (pessimistic scheduling), runtime-owned bundle construction is
the cleaner fit because tasks already wait on predecessors before committing.
Initial-version write permits come from `write_permit_pool`; non-initial ones
are part of the task-local bundle that the runtime materializes only after the
matching predecessor slots have been waited on.

### 8g. Architecture summary

```
┌──────────────────────────────────────────────────────────────────┐
│  Coordinator (sequential — IS the reference order)               │
│                                                                  │
│  register_task_concurrent                                        │
│    distribute WritePermit from ConcurrentRtState.write_permit_pool (ghost) │
│    register VDC slots (exec)                                     │
├──────────────────────────────────────────────────────────────────┤
│  Workers (concurrent — parallel execution)                       │
│                                                                  │
│  run_registered_task_concurrent:                                 │
│    wait → body(store) → materialize permits                      │
│      → commit_effects_concurrent → notify_successors_with_permits│
├──────────────────────────────────────────────────────────────────┤
│  Store (user-provided, trusted)                                  │
│                                                                  │
│  StoreHandle<S>  ← external_body wrapper                         │
│    CommitStore trait  ← user implements (InMemoryStore, DB, etc.) │
└──────────────────────────────────────────────────────────────────┘
```

Key properties:

- Sequential coordinator spawn (reference ordering)
- Pure computation task body: `FnOnce(&StoreHandle<S>) -> (T, writes)`
- `store.apply()` bundled with ghost write permit commits at worker time
- Ghost ordering proof constructed at commit time via per-object `ObjInvariant`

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

The refinement proof connects concurrent write permit advances to sequential
`advance_head`:

```rust
proof fn lemma_advance_write_permits_refines_head(permits: WritePermitList)
    requires permits.wf(), permits.no_overflow(),
    ensures
        advance_write_permit_versions(permits) == advance_head(permits.versions(), permits.objs()),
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
| `commit_one` | **Verified** | Per-object invariant open + agree + update |
| `commit_effects_concurrent_ghost` | **Verified** | Loop of `commit_one` |
| `lemma_advance_write_permits_refines_head` | **Verified** | Refinement |
| `commit_effects_concurrent` (exec) | **Verified** | Calls trusted `store.apply` + verified ghost loop |
| `StoreHandle.apply` | **Trusted** | `external_body`, delegates to `CommitStore` trait |
| `StoreHandle.read` | **Trusted** | `external_body`, delegates to `CommitStore` trait |
| Signal write permit transfer | **Trusted** | Existing `VerifiedNotify` `external_body` |

The store is the only new trusted component, following the same pattern as
existing trusted substrate (DashMap, crossbeam-channel, Mutex+Condvar).

## 12. What's Pruned (vs. previous overdesign)

| Removed | Reason |
|---------|--------|
| `DependencyLinearizer` trait, `NoopLinearizer` | One call site, premature genericity |
| `CompletionList<C>`, `ConcurrentCommitResult<C>` | Existed only for linearizer |
| `ConcurrentPermit` | Translation layer duplicating `TaskPermit` metadata |
| `ObjAuthorityList`, `OpenInvariantCreditList` | Internal to exec fn |
| `concurrent_commit_and_prove` | Re-introduces global serialization |
| `ConcurrentCommitProof`, bridge specs | Witness struct repackaging existing data |

## 13. PoWER Mapping

| PoWER pattern | Our adaptation |
|---------------|----------------|
| `GhostVar`/`GhostVarAuth` split | `WritePermit` (ghost_var) + `ObjVersionInner` (auth in invariant) |
| Exec API with ghost contract | `commit_effects_concurrent` (exec fn) |
| `OpenInvariantCredit` bridge | Created inside `commit_one` — internal |
| `only_key_matters` isolation | `lemma_advance_head_commutes` (existing) |
| Key-value store | `CommitStore` trait + `StoreHandle` wrapper |
| `OpPerm` + `tracked_unwrap` | Deferred: signal trust reduction |

## 14. Implementation Status

Phases 1–2 are complete. The sequential ghost path has been fully removed:
`commit_effects_ghost`, `TaskPermit`, `resolved`, `all_deps_resolved` removed
from the framework; `sync/` module (pessimistic + tokenized) removed entirely.
`commit_effects_concurrent` is the sole commit API;
`spawn_task_verified_concurrent` is the sole spawn path.

### Verification chain: from worker commit to determinism theorem

```
Worker calls commit_effects_concurrent(store, task_id, writes, invariants, permits)
    │
    ├─ store.apply(task_id, writes)           ← runtime effect (trusted)
    │
    └─ commit_effects_concurrent_ghost(invariants, permits)
         │
         ├─ for each object: commit_one(inv, ghost_var)
         │     opens AtomicInvariant, advances GhostVar by +1
         │
         └─ result: advanced WritePermitList where
              result.versions()[obj] == permits.versions()[obj].next_spec()
                                                    │
     lemma_advance_write_permits_refines_head ────────┘
         │
         └─ advance_write_permit_versions(permits)
            == advance_head(permits.versions(), permits.objs())
                                                    │
     This IS what advance_head does (spec level) ───┘
         │
         └─ dep_state.head = advance_head(old_head, writes)
                                                    │
     lemma_inductive_n_tasks ───────────────────────┘
         │
         └─ per_object_version_correct(final_state, log, obj)
            for all obj
                                                    │
     theorem_deterministic_execution ───────────────┘
         │
         └─ abstraction(dep_state) == sequential_execution(log)
```

Each link is machine-checked by Verus. The only trusted pieces are the store
(`CommitStore` trait), the blocking substrate (Mutex/Condvar/DashMap/crossbeam),
and the user-supplied task body.

### Phase 3 (deferred): Extensions

- Signal trust reduction — model `VerifiedNotify` as `AtomicInvariant<Option<WritePermit>>`
- Verified store specs — optional `spec fn apply_spec` on `CommitStore` for
  users who want to verify their store implementation against the ghost model
- Optimistic concurrency control: execute-then-commit strategy where tasks
  execute speculatively and validate at commit time (no sequential spawn,
  same `commit_effects_concurrent` exec fn)
