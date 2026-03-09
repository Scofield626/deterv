# sync_rt Design Specification

Deterministic concurrent execution runtime verified in Verus.

## 1. Purpose

`sync_rt` is a concurrent runtime built on synchronous primitives (OS threads and
`AtomicBool` spin-waits), replacing the async `runtime/` crate which uses tokio tasks
and `tokio::sync::Notify` — opaque to the Verus verifier. Tasks run concurrently across
threads; the name "sync" refers to avoiding async/await (which is incompatible with vstd),
not to sequential execution. This puts the execution code directly in the Verus world so
the structural correspondence between exec and ghost lifecycle proofs is inspectable by
the verifier.

**Goal:** Enable Verus to verify that the exec task lifecycle (register, await
dependencies, execute body, signal successors) structurally matches the ghost protocol
(register_task, all_deps_resolved, commit_effects, notify).

## 2. Architecture Overview

```
┌─────────────────────────────────────────────────────────┐
│                    User Code                            │
│ spawn_task_sync(pool, vdc, obj_versions, id, state, body) │
└──────────────────────────┬──────────────────────────────┘
                           │
┌──────────────────────────▼──────────────────────────────┐
│              sync_rt/task.rs  (VERIFIED)                 │
│  Orchestrator: register → submit worker                 │
│  Worker: wait → cleanup → body → signal                 │
└───┬──────────┬──────────┬──────────────────┬────────────┘
    │          │          │                  │
    ▼          ▼          ▼                  ▼
 pool.rs    vdc.rs    signal.rs        lifecycle.rs
 (TRUSTED)  (TRUSTED)  (MIXED)         (VERIFIED)
 SyncPool    SyncVdc    SyncNotify      proof harness
 PoolHandle  SyncVdc    ghost bridge    lifecycle_with_
             State      wait/notify     sync_rt_controller
```

### Three-layer structure

| Layer | Path | Role |
|-------|------|------|
| **Framework** | `framework/` | Ghost state (`DepState`, `Permit`), boundary contract (`commit_effects`), types (`ObjId`, `SeqNum`) |
| **Protocol** | `sync/pessimistic/` | `DepController`, `register_task`, `commit_and_prove` → `CommitProof` |
| **Runtime** | `sync_rt/` | Exec implementation: thread pool, VDC, signals, task orchestration |

The framework and protocol layers are fully verified. The runtime layer bridges exec
code to the verified ghost protocol. The design goal is to minimize the amount of
runtime code that must be trusted (marked `external_body`).

### Additional design directions from `verus_wisdom.md`

The synthesis in [verus_wisdom.md](verus_wisdom.md) suggests several concrete
refinements that fit `sync_rt` well:

- Treat the remaining wait/signal reasoning as a small transition system with
  proof-carrying resources, not as ad hoc bridge lemmas.
- Split worker state into **thread-local** data (registration bundle, witness
  batches, body result) and **shared** data (`SyncNotify`, VDC slot table), so
  most reasoning stays sequential and local.
- Prefer a transactional/cursor-style worker API over a loose collection of
  functions. A `RegisteredTaskCursor`-style interface would let us verify
  concurrency control separately from task-body execution.
- Prefer **persistent/read-many signal facts** over linear wait tokens for the
  remaining wait bridge. A single committed predecessor may unblock multiple
  successors, so the final handoff is structurally closer to a persistent guard
  than to a one-shot withdrawal.
- Use EPR only for isolated relational submodules if needed. The current
  slot/version arithmetic and sequence-heavy proofs are not a good primary EPR
  target.
- Continue splitting large proof files for context pruning; `sync_rt/vdc.rs`
  is now large enough that further modularization will likely pay for itself.

## 3. Core Types

### Framework types (fully verified)

| Type | File | Description |
|------|------|-------------|
| `ObjId` | `framework/types.rs` | Object identifier (`{ id: u64 }`) |
| `SeqNum` | `framework/types.rs` | Version number (`{ value: u64 }`), with `next_spec()`/`next_exec()` |
| `TaskId` | `framework/types.rs` | Alias for `u64` |
| `INITIAL_VERSION` | `framework/types.rs` | Constant `2` — the starting version for all objects |
| `DepState` | `framework/ghost_state.rs` | Tracked: `{ head: Map<ObjId, SeqNum>, completed_tasks: Set<TaskId> }` |
| `Permit` | `framework/ghost_state.rs` | Tracked: `{ task_id, deps: Map<ObjId, SeqNum>, writes: Set<ObjId> }` |
| `CommitProof` | `sync/pessimistic/protocol.rs` | Tracked linear token: proof that commit happened |

### Runtime types

| Type | File | Verified? | Description |
|------|------|-----------|-------------|
| `SyncPool` | `pool.rs` | external_body | Fixed-size thread pool with mpsc work queue |
| `PoolHandle<T>` | `pool.rs` | external_body | Joinable handle for submitted task (one-shot mpsc channel) |
| `SyncNotify` | `signal.rs` | verified | One-shot `atomic_ghost::AtomicBool` spin-wait signal |
| `SyncVdc` | `vdc.rs` | external_body | `RwLock<HashMap<(u64,u64), Arc<SyncNotify>>>` |
| `SyncVdcState` | `vdc.rs` | verified (tracked) | Ghost state token: `{ registered: Map<ObjId,SeqNum>, allocated_task_ids: Set<TaskId> }` |
| `SpawnedTask<T>` | `task.rs` | verified | `PoolHandle<T>` + tracked `SyncRtRegistrationWitness` |

### Ghost witness types (all verified, proof-only)

| Type | File | Description |
|------|------|-------------|
| `SyncRtRegistration` | `vdc.rs` | `{ permit: Permit, controller: DepController }` |
| `SyncRtRegistrationWitness` | `vdc.rs` | Registration + per-object `WaitWitness` + `SignalObligation` maps |
| `WaitWitness` | `vdc.rs` | Ghost meaning of one prior handle: `{ obj, ver }` |
| `SignalObligation` | `vdc.rs` | Ghost meaning of one next handle: `{ obj, next_ver }` |
| `SyncRtWaitWitnessBatch` | `vdc.rs` | Worker-facing copy of wait witnesses |
| `SyncRtSignalWitnessBatch` | `vdc.rs` | Worker-facing copy of signal obligations + writes |
| `CommittedVersionToken` | `committed.rs` | Proof token for one committed `(obj, ver)` |
| `SyncRtCommittedVersionBatch` | `committed.rs` | Per-object committed-version tokens derived from `CommitProof` |

## 4. Task Lifecycle

Every task goes through five phases. The exec steps are structurally matched to ghost
operations — this correspondence is what the Verus proofs verify.

### Phase 1: Uniqueness Precondition

```
requires unique_obj_ids(obj_versions@)
```

Callers must supply `obj_versions` with no duplicate `ObjId`s. This is enforced as a
spec precondition (`unique_obj_ids`) on all `spawn_task_sync*` entry points, replacing
the previous runtime deduplication step.

Ghost model: `obj_versions_write_set()` (collapses to object set),
`first_occurrence_map()` (with uniqueness, first occurrence = only occurrence).

### Phase 2: Registration

```
vdc.register_task_bundle_with_state(task_id, obj_versions, state)
  → { prior_slots, next_slots, prior_handles, next_handles }
```

For each `(obj, seq)` in `obj_versions`:

- **Prior handle**: If `seq > INITIAL_VERSION`, get-or-create the signal at slot
  `(obj, seq)`. The predecessor task will signal this slot when it commits. The current
  task will wait on it.
- **Next handle**: Get-or-create the signal at slot `(obj, seq+1)`. The current task
  will signal this slot after its body completes.

The concrete worker path now carries both the slots and the handles, so the
wait/notify wrappers can require that each concrete handle matches the exact
slot named by registration.

Ghost model: `register_task(ctrl, task_id, write_set, dep_state) → Registration { permit, controller }`.
The registration bumps `controller.registered[obj]` by 1 for each written object and
produces a `Permit` whose `deps` map records the prior registered version (the version
the task must wait for).

### Phase 3: Await Dependencies (worker thread)

```
wait_on_prior_handles(prior_slots, prior_handles, wait_batch)
```

Spin-waits on each prior `SyncNotify` handle. Each `handle.wait()` blocks until the
predecessor task calls `handle.notify_one()`.

Ghost model: `await_one_witness_proof(witness, dep_state)` — trusted ghost bridge
asserting that after `wait()` returns, `resolved(dep_state, obj, ver)` holds.
`lemma_sync_rt_waits_resolve_permit()` folds per-object resolved facts into
`all_deps_resolved(dep_state, permit)`.

Clarification:

- this remaining bridge is not blocked on `atomic_ghost`
- the missing ingredient is a proof-carrying committed-version token or
  dep-state invariant that can be deposited at notify time and consumed at
  wait-return time
- because one signaled slot may be observed by multiple successor tasks, the
  final exec-side handoff likely needs a persistent/read-many fact or guard,
  not a linear token withdrawal

### Phase 4: Execute Body (worker thread)

```
vdc.remove_prior(obj_versions)      // cleanup, no ghost counterpart
let value = invoke_task_body(body)
```

After all dependencies are satisfied, the awaited slots are cleaned from the VDC map
(pure exec optimization), then the user's closure runs. `invoke_task_body` is
`external_body` — it isolates the opaque user closure from the verified structure.

Ghost model: `commit_and_prove(dep_state, permit) → CommitProof`. The commit advances
`dep_state.head[obj]` by +1 for each written object and records the task in
`completed_tasks`.

Design note:

- The worker does not literally call `commit_and_prove`, because `DepState`
  does not cross the pool boundary.
- The chosen plan is to justify this phase with a simulation lemma: the exec
  worker refines `lifecycle_with_sync_rt_controller`, which does produce the
  `CommitProof`.

### Phase 5: Signal Successors (worker thread)

```
notify_successors_for_signal_batch(next_slots, next_handles, signal_batch)
```

After the body returns normally, signal all successor handles. Each successor waiting
on one of these slots will unblock.

Ghost model: The `CommitProof` is a linear token proving that commit happened before
signaling. The exec code enforces commit-before-signal structurally: `body()` returns,
then `notify_one()` is called.

Design note:

- `notify_successors_for_signal_batch` remains the exec API used by the worker.
- Its semantic justification is the chosen Phase 6A simulation lemma, not a
  deferred join-side commit.

### Submission to Thread Pool

The worker closure (phases 3-5) is submitted to the pool via `pool.submit(...)`.
The pool returns a `PoolHandle<T>` that the caller can `.join()` to block until the
task completes and retrieve the result.

## 5. Module Details

### pool.rs — Thread Pool

**Purpose:** Amortize thread creation across all tasks.

**Implementation:**

- `SyncPool::new(n)` spawns `n` worker threads sharing an `Arc<Mutex<mpsc::Receiver<BoxedTask>>>`
- `SyncPool::submit(f)` type-erases the closure, sends it through the mpsc channel,
  and returns a `PoolHandle<T>` backed by a one-shot mpsc channel for result delivery
- Workers wrap closures in `catch_unwind` for panic safety
- `SyncPool::shutdown()` drops the sender (closing the channel) and joins all workers

**Trust:** Entirely external to Verus. This is irreducible — vstd provides
`vstd::thread::spawn` and atomics but no channels, `Mutex`, `Condvar`, or `UnsafeCell`,
and `unsafe impl Send/Sync` is forbidden. The pool is specified to the verifier via
two `assume_specification` declarations for `submit` and `join`.

### signal.rs — One-Shot Signals

**Purpose:** Inter-task synchronization primitive.

**Exec (verified, with `spin_loop` specified via `assume_specification`):**

- `SyncNotify::new()` — creates `atomic_ghost::AtomicBool(false)`
- `SyncNotify::notify_one()` — verified `store(true)` on the ghost atomic and
  deposits a matching per-slot signal token into the atomic invariant
- `SyncNotify::wait()` — verified spin-loop on `load()` with `std::hint::spin_loop()`
- `SyncNotify::inspect_signal_state()` — proof-side reader exposing the current
  ready bit together with a pure read-only view of the stored per-slot signal fact

**Ghost bridge (trusted):**

- `await_one_witness_proof(witness, dep_state)` — after `wait()` returns,
  `resolved(dep_state, witness.obj, witness.ver)` holds

Clarification:

- `atomic_ghost::AtomicBool` is already sufficient for the one-shot signal
  itself
- `SyncNotify` no longer uses a trivial ghost invariant; it now stores a
  persistent per-slot signal token and exposes a guard-like proof reader
- the remaining trust is the commit-to-wait ghost handoff, not the atomic
  wrapper

**Verified exec wrappers:**

- `wait_on_prior_handles(slots, handles, wait_batch)` — loop calling
  `handle.wait()`, with a precondition tying each handle to the slot/witness map
- `notify_successors(handles, _proof: CommitProof)` — loop calling `handle.notify_one()`,
  requires `CommitProof` (structural commit-before-signal)
- `notify_successors_for_signal_batch(slots, handles, signal_batch)` — same
  loop, using slot-bearing registration bundles and registration-derived signal
  obligations instead of `CommitProof`

**Verified proof:**

- `lemma_resolved_deps_imply_all_deps_resolved(permit, dep_state)` — folds per-object
  `resolved` into `all_deps_resolved`

### committed.rs — Committed-Version Tokens

**Purpose:** Proof-side handoff from `CommitProof` to successor wait resolution.

**Verified proof API:**

- `committed_batch_from_signal_batch(signal_batch, proof)` — derives per-object
  committed-version tokens from a `CommitProof`
- `lemma_committed_tokens_signal_to_wait(...)` — reinterprets those committed
  versions as the exact wait witnesses of a successor task
- `lemma_committed_batch_resolves_wait_batch(...)` — discharges a wait batch
  into `resolved(...)` once the current head is at or above the committed version

**Current role:**

- this is the proof substrate for P9
- the two-task chain harness now demonstrates the handoff entirely in verified code
  and folds the resulting resolved wait witnesses through a verified core lifecycle lemma
- the attempted exec wiring was reverted; the runtime still uses
  `await_one_witness_proof` on the wait side

### vdc.rs — Versioned Dependency Controller

**Purpose:** Map from `(ObjId, SeqNum)` slots to `Arc<SyncNotify>` handles, implementing
the dependency graph at runtime.

**Exec (trusted):**

- `SyncVdc::new()` — empty `RwLock<HashMap>`
- `SyncVdc::get_prior_and_update(task_id, obj_versions, ignore_prior, ignore_next)` —
  registration: get-or-create prior/next signal handles (requires unique ObjIds)
- `SyncVdc::register_task_with_state(...)` — same, but updates tracked `SyncVdcState`
- `SyncVdc::remove_prior(obj_versions)` — cleanup after waiting
- `SyncVdc::next_task_id()` / `next_task_id_with_state()` — monotonic counter

**Ghost model (verified):**

- `SyncVdcState { registered: Map<ObjId, SeqNum>, allocated_task_ids: Set<TaskId> }` —
  tracked ghost state mirroring the exec VDC
- `registered_view()` / `allocated_task_ids()` — uninterpreted spec fns linking exec to ghost
- `state_matches(state)` — relates exec controller to its tracked ghost state
- `well_formed()` — all registered versions >= `INITIAL_VERSION`

**Ghost registration model (verified):**

- `obj_versions_write_set(seq)` — object set from `obj_versions` list
- `first_occurrence_map(seq)` — first `(obj, seq)` for each object (dedup model)
- `registered_version_from_view(registered, obj)` — defaulting to `INITIAL_VERSION`
- `register_task_model(...)` — proof wrapper around `register_task`
- `register_task_model_with_witnesses(...)` — also bundles `WaitWitness`/`SignalObligation`
- `register_task_model_from_registered_view(...)` — starts from a registered-view snapshot
- Multiple `_from_vdc_state` variants for tracked state threading

### task.rs — Task Orchestration

**Purpose:** Public API — the main entry points for spawning tasks.

The two public spawn functions are **verified** (not external_body):

| Function | Ghost state | Returns |
|----------|-------------|---------|
| `spawn_task_sync` | `&mut SyncVdcState` | `PoolHandle<T>` |
| `spawn_task_sync_with_registration` | `&mut SyncVdcState` + `&DepState` | `SpawnedTask<T>` |

**`spawn_task_sync`** is now the mandatory stateful entry point:

```
requires vdc.state_matches(*old(state)),
         old(state).allocated_task_ids.contains(task_id),
         unique_obj_ids(obj_versions@)
```

Register via `register_task_with_state` → submit worker to pool. The task ID is
expected to come from `next_task_id_with_state`.

**`spawn_task_sync_with_registration`** additionally constructs the full proof-side
registration witness and derives worker-local wait/signal batches:

```
ensures  task.registration@.registration.permit.task_id == task_id,
         wait_witnesses_match_permit(...),
         signal_obligations_match_permit(...)
```

**Internal verified functions:**

- `run_registered_task(...)` — worker body: wait → cleanup → invoke_task_body → signal
- `run_registered_task_with_witnesses(...)` — same, carrying ghost witness batches
- `invoke_task_body(body)` — `external_body` wrapper isolating the opaque user closure

### lifecycle.rs — Proof Harness

**Purpose:** End-to-end ghost-side lifecycle proof and concrete two-task harness.

**`lifecycle_with_sync_rt_controller`** — proof fn that models the full lifecycle:

1. `register_task_model_with_witnesses` → registration + wait/signal witnesses
1. `lemma_sync_rt_waits_resolve_permit` → all deps resolved after waiting
1. `commit_and_prove(dep_state, permit)` → `CommitProof`
1. `lemma_commit_proof_matches_signal_obligations` → signals match ghost versions
1. `lemma_commit_preserves_controller_inv` → controller invariant maintained

**`harness_sync_rt_two_task_chain`** — concrete two-task proof:

- T1 on object `obj` at `INITIAL_VERSION` (no-wait case)
- T2 on same object at `INITIAL_VERSION + 1` (wait case)
- Proves both complete, head advances to `INITIAL_VERSION + 2`

## 6. Trust Boundary

### What is trusted (external_body / external)

| Item | Kind | File | Why |
|------|------|------|-----|
| `SyncPool` struct | external_body | pool.rs | Contains `mpsc::Sender` + worker threads |
| `PoolHandle<T>` struct | external_body | pool.rs | Contains `mpsc::Receiver` |
| `SyncPool` impl | external | pool.rs | Channel send, thread spawn/join |
| `PoolHandle<T>` impl | external | pool.rs | Channel recv |
| `SyncPool::submit` | assume_spec | pool.rs | Verus-visible signature for submit |
| `PoolHandle::join` | assume_spec | pool.rs | Verus-visible signature for join |
| `std::hint::spin_loop` | assume_spec | signal.rs | Verus-visible spec for spin wait hint |
| `await_one_witness_proof` | external_body | signal.rs | Ghost bridge: wait → resolved |
| `SyncVdc` struct | external_body | vdc.rs | RwLock + HashMap |
| `SyncVdc` trusted exec primitives (7) | external_body | vdc.rs | Lock/map operations |
| `invoke_task_body` | external_body | task.rs | Opaque user closure |

**Total:** 12 external_body + 2 external impls + 3 assume_specification

### What is verified

- `spawn_task_sync` and `spawn_task_sync_with_registration` (task.rs)
- `run_registered_task` and `run_registered_task_with_witnesses` (task.rs)
- `SyncNotify::{new, notify_one, wait}` (signal.rs)
- `wait_on_prior_handles` and `notify_successors*` exec loops (signal.rs)
- `lemma_resolved_deps_imply_all_deps_resolved` (signal.rs)
- `committed.rs` committed-version token API
- All ghost registration model functions (vdc.rs: ~15 spec/proof fns)
- `compute_slots` (vdc.rs)
- `simulate_sync_rt_worker`, `lifecycle_with_sync_rt_controller`, and both harnesses (lifecycle.rs)
- concrete slot identity is threaded through the proof-carrying worker path
- `lemma_next_slots_match_signal_batch` (vdc.rs)

**Verification status:** 100 verified, 0 errors

### Irreducible trust floor

The current likely floor is:

- `SyncPool` struct + impl + assume_spec for submit (no vstd channels)
- `PoolHandle` struct + impl + assume_spec for join (no vstd channels)
- `std::hint::spin_loop` assume_spec
- `invoke_task_body` (opaque closure call)

The remaining trusted items are concentrated in the VDC lock/map substrate and
the single wait-side ghost bridge `await_one_witness_proof` on the runtime
worker path.

## 7. CommitProof Closure

The original challenge was that the ghost lifecycle requires
`commit_and_prove(&mut DepState, permit) -> CommitProof` before signaling successors,
but `DepState` cannot cross the thread-pool boundary.

**Current closure argument:**

- `notify_successors(handles, proof: CommitProof)` exists and is verified — it
  structurally enforces commit-before-signal by requiring the linear `CommitProof` token
- But workers use `notify_successors_for_signal_batch(slots, handles, signal_batch)` instead,
  which carries registration-derived signal obligations but not an exec-thread proof token
- `simulate_sync_rt_worker` proves that the worker's register → wait → body → signal
  shape refines the ghost lifecycle and yields a `CommitProof` matching the same
  signal obligations
- So the semantic gap is closed by simulation, even though the worker still does not
  literally transport a `CommitProof` through the pool

What still remains after that:

- the signal-side commit argument is closed semantically
- the wait-side `resolved(...)` step is still trusted because no committed-version
  token is materialized for later consumption by the waiter
- finishing that last step is structurally closer to the tokenized path than to
  the atomic rewrite itself

P9 foundation remains landed:

- `committed.rs` derives per-object committed-version tokens from `CommitProof`
- `harness_sync_rt_two_task_chain_via_committed_tokens` proves that those tokens
  are sufficient to discharge the successor wait witness on the proof side
- `lemma_sync_rt_resolved_wait_witnesses_resolve_permit` folds those resolved
  wait witnesses into `all_deps_resolved` in verified code
- an exec-wiring attempt was reverted after it broke verification, so the
  remaining step is still to thread that token batch through the exec
  `SyncNotify` notify/wait path without regressing the verified checkpoint

Refined direction from `verus_wisdom.md`:

- the linear tokens in `committed.rs` are still useful proof artifacts
- but the exec handoff should likely deposit a **persistent per-slot signal
  fact** into `SyncNotify`, then let waiters obtain read-only proof guards for
  that fact
- this matches the deposit/guard pattern used in other Verus systems better
  than trying to physically move one linear token through a fan-out signal path

## 8. Usage Example

```rust
// Create infrastructure
let pool = SyncPool::new(4);
let vdc = Arc::new(SyncVdc::new());
let tracked mut state = vdc.init_state();

// Define objects and versions
let obj_a = ObjId { id: 1 };
let v0 = SeqNum::from_u64(INITIAL_VERSION);

// Spawn task 1: write obj_a at version v0
let id1 = vdc.next_task_id_with_state(Tracked(&mut state));
let h1 = spawn_task_sync(
    &pool,
    vdc.clone(),
    vec![(obj_a, v0)],
    id1,
    Tracked(&mut state),
    || { /* task body */ 42 },
);

// Spawn task 2: depends on task 1 (same object, next version)
let v1 = v0.next_exec();
let id2 = vdc.next_task_id_with_state(Tracked(&mut state));
let h2 = spawn_task_sync(
    &pool,
    vdc.clone(),
    vec![(obj_a, v1)],
    id2,
    Tracked(&mut state),
    || { /* runs after task 1 */ 99 },
);

// Join both
let r1 = h1.join(); // Ok(42)
let r2 = h2.join(); // Ok(99) — guaranteed to run after task 1
pool.shutdown();
```

## 9. Dependency Model

Tasks declare the objects they access via `obj_versions: Vec<(ObjId, SeqNum)>`.
Two tasks conflict (have a dependency edge) when they mention the same `ObjId` with
adjacent `SeqNum` values. The VDC makes this implicit dependency explicit:

```
Task A: (obj, v)   → registers signal at slot (obj, v+1)
Task B: (obj, v+1) → waits on signal at slot (obj, v+1)
```

Task B blocks until Task A signals slot `(obj, v+1)` after completing.

For first versions (`seq == INITIAL_VERSION`), no predecessor exists, so no wait
handle is created. This is the "no-wait case" — the task can proceed immediately.

The `SyncVdc` uses get-or-create semantics: whichever task (predecessor or successor)
touches the slot first creates the `SyncNotify`; the other gets the existing one.
This makes registration order-independent.

## 10. Panic Safety

Workers wrap user closures in `std::panic::catch_unwind`. If the closure panics:

- The panic is caught and converted to `Err(String)` in the `PoolHandle`
- The worker thread survives and returns to the pool
- **Successor signals are NOT sent** on the panic path (only on normal return)

This means a panicking task will cause its successors to deadlock (spin forever).
This is correct behavior: the ghost protocol only models normal completion.

## 11. Files Quick Reference

| File | Lines | Role |
|------|-------|------|
| `sync_rt/mod.rs` | 70 | Module declarations and re-exports |
| `sync_rt/pool.rs` | 126 | Thread pool (`SyncPool`, `PoolHandle`) |
| `sync_rt/signal.rs` | 170 | Signals (`SyncNotify`) + ghost bridge + verified exec loops |
| `sync_rt/vdc.rs` | 1146 | VDC exec + ghost registration model |
| `sync_rt/task.rs` | 224 | Spawn functions + worker bodies (all verified) |
| `sync_rt/lifecycle.rs` | 546 | Lifecycle proof + harnesses |
| `tests/sync_rt_integration.rs` | 397 | Mirror impls + 8 integration tests |
