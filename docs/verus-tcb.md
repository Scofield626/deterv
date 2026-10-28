# Verified Runtime TCB Inventory

This file is the repo-specific trust inventory for the current Verus proof
surface. It lists every `external_body`, `assume_specification`, and
`uninterp spec` in the framework and verified runtimes, along with the exact
predicate each trusted item contributes, why it is still trusted, and which
verified call paths depend on it.

Scope notes:

- This inventory covers the current TSM-refactored `verified_rt/` design after
  the authority-cell rollout.
- `#[verifier::external_trait_specification]` items are not listed because the
  inventory focuses on `external_body`, `assume_specification`, and `uninterp spec`.
- User-supplied task bodies and `CommitStore` implementations remain trusted
  runtime code but are not part of this annotation inventory.

Final-value equality uses the [deterministic-task assumption](task-semantics.md#deterministic-task-assumption), no-bypass restriction, and faithful-storage assumptions.
Verus checks the value induction in `lemma_task_value_refinement`, from per-invocation premises to reference outputs.
For the optimistic runtime, `EpochOutput::lemma_serial_results` establishes those premises in Verus for callbacks that satisfy `deterministic_optimistic_task`.
For the pessimistic runtime, establishing them from runtime evidence is a written argument, outside Verus.
The pessimistic runtime's checked theorem covers final versions and task completion.
For the pessimistic runtime, these assumptions introduce no new trusted annotations or verified task-body contracts.

## Summary of TSM-refactor trust changes

| Item | Before | After |
|---|---|---|
| `assume(false)` in `authority_cell.rs` | 2 | 0 |
| `materialize_issued_*` escape hatches | 2 | 0 |
| `pending_take_caps` ghost-map apparatus | ~600 LOC | deleted |
| `AuthorityCell` outer struct | `external_body` trusted shell | verified struct with SM instance |
| `AuthorityCell::new` | `external_body` constructor | verified constructor |
| Former coordinator permit pool | ghost permit pool | deleted; initial permits stay in coordinator-owned `VdcState` |

## Inventory

### `framework/store.rs`

- `StoreHandle<S, ReadWrite>::id` (`uninterp spec`)
  Identifies the immutable handle, without exposing a mutable view of store contents.
  Application witnesses preserve this identity until release checks the intended store.

- `StoreHandle<S, ReadWrite>::apply` (`external_body`)
  Trusted predicate: applies concrete writes to the runtime store **and mints a
  `Tracked<StoreWitness<S::Value>>` (via `Tracked::assume_new` inside this
  trusted body) whose `store_map()` maps each written object to the supplied
  value**. This postcondition is the value-refinement trust boundary: the
  framework trusts the store to perform the write, and the witness is the
  proof-side reflection of that fact. Because the witness type has no other
  constructor, `commit_effects` cannot return without the physical
  write actually running.
  The value claim is stated only for keys occurring **once** in `writes`: an
  unconditional claim would be self-contradictory (hence unsound) for
  duplicate keys, and `writes` comes from an arbitrary user task body, so
  uniqueness cannot be required.
  Duplicated keys have no stored-value guarantee.
  The witness also records the handle identity, task ID, exact ordered write vector, and a historical snapshot of the borrowed input permits.
  This snapshot does not duplicate permit ownership.
  Application requires ownership of the declared permits and write authorization; the underlying `CommitStore` interface is unchanged.
  Justification: `CommitStore::store_apply` is an external runtime effect.
  Downstream callers: `framework/commit.rs::commit_effects`.

- `StoreWitness<V>` (`external_body` tracked struct) and its metadata accessors
  (`uninterp spec`)
  Trusted predicate: a ghost token attesting to store contents after a write;
  only minted by `apply`.
  Downstream callers: `CommittedEffects::release` and pessimistic successor publication.
  These verified consumers require application evidence; a version-only contract is insufficient.

- `StoreHandle<S, ReadWrite>::read` (`external_body`)
  Trusted predicate: returns the runtime store's current concrete value for one
  object.
  Justification: `CommitStore::store_read` is an external runtime effect.
  Downstream callers: framework helpers and runtime tests that read through a
  `ReadWrite` handle.

- `StoreHandle<S, Optimistic>` operations (`external_body`) and `values` (`uninterp spec`)
  Trusted predicate: `read` returns an object's current value, and `contains` reports whether the object has a value.
  `write` changes only the stated object's value, and `clear` removes every object.
  `merge` moves every object from the epoch-local committed store into the store, replacing existing values, and leaves the source empty.
  Distinct handles share no state, so writing the epoch-local committed store leaves the store's values unchanged.
  Justification: `OptimisticCommitStore` extends `CommitStore` with exclusive-access operations; both are external runtime effects.
  `contains` and mutating operations take `&mut self`, so implementations need no locks, and `values` changes only under exclusive ownership.
  Downstream callers: `run_epoch`, `ReadView::get`, and `validate_reads`.

`TaskStore::read` is verified and checks declared access before using the trusted read above.
`reject_access` is a trusted, unconditionally panicking failure shell.
See [task semantics](task-semantics.md) for assumptions about access to shared store state, including through captured references.

### `verified_rt/pool.rs` and `shared/worker_pool.rs`

- `LocalFuture<T>` (`external_body`) and `predicate` (`uninterp spec`)
  Trusted predicate: owns one boxed future whose completed output satisfies the predicate.
  Justification: a concrete return type is needed for verified factory-closure postconditions.
  Downstream callers: joinable and detached worker factories.

- `LocalFuture::new` (`external_body`)
  Trusted predicate: any value satisfying the wrapper predicate equals the supplied future's output after completion.
  Justification: boxing and dynamic future polling are outside Verus.
  Downstream callers: factories wrapping `run_registered_task`.

- `TrustedPool` (`external_body`) and its implementation (`external`)
  Trusted predicate: owns worker threads and their shared input queue.
  Justification: the wrapper delegates thread creation, queue wakeups, and shutdown to `shared/worker_pool.rs`, included as an `external` module.
  Workers share the existing Crossbeam queue and each drives a Tokio `LocalSet`.
  The optimistic runtime reuses this implementation through its own submission and completion adapter.
  A Tokio notification wakes idle queue receivers; registration precedes the queue check to prevent lost wakeups.
  Closing the queue wakes all receivers, and awaiting each `LocalSet` drains its tasks.
  Factories cross threads with `Send`; futures remain on the thread that constructs them.
  This avoids [Verus issue #2323](https://github.com/verus-lang/verus/issues/2323) without disabling lifetime checks.
  Downstream callers: verified spawn paths and harness setup.

- `PoolHandle<T>` (`external_body`) and `predicate` (`uninterp spec`)
  Trusted predicate: owns the one-shot result receiver for one submitted task.
  Justification: wraps the existing bounded Crossbeam result channel.
  Downstream callers: task joins.

- `TrustedPool::submit` (`assume_specification`)
  Trusted predicate: requires the factory precondition and binds successful handle results to a future satisfying the factory postcondition.
  Each successful result must also satisfy that future's predicate.
  Justification: channel delivery, factory execution, future polling, and panic transport remain trusted.
  Downstream callers: `spawn_task`.

- `TrustedPool::submit_detached` (`assume_specification`)
  Trusted predicate: requires the factory precondition and returns `Submitted` evidence.
  Any value satisfying the evidence predicate satisfies the predicate of a future that the factory may return, as for `submit`.
  It provides no completion evidence.
  Justification: the same queue and local-executor implementation as joinable submission.
  Downstream callers: detached runtime scheduling.

- `Submitted<T>` (`external_body`) and `predicate` (`uninterp spec`)
  Trusted predicate: evidence that the pool accepted one detached factory; it carries no result.
  Justification: only `submit_detached` creates it, so neither `spawn_task_impl` nor `spawn_task_detached` can skip submission.
  Downstream callers: `spawn_task_impl`, `spawn_task_detached`.

- `PoolHandle::join` (`assume_specification`)
  Trusted predicate: successful results satisfy the handle predicate; errors provide no completion evidence.
  If `no_pool_job_panics()` holds and the join returns, its result is `Ok`.
  This uninterpreted predicate excludes panics in every pool job, including factories, futures, and pool code; Verus does not prove it.
  It does not imply termination.
  Justification: consuming the result receiver returns a future's output at most once.
  Workers drain their local tasks without cancelling jobs, so a returned error means the factory or future panicked.
  Dropping a handle detaches its task rather than aborting it.
  Downstream callers: verified `TaskHandle` join methods.

Explicit pool shutdown drains the queue and local tasks before joining worker threads.
It can wait indefinitely after a predecessor fails or abandons its permits.
Pool destruction without explicit shutdown does not promise completion.
The final theorem requires successful completion evidence and terminal permits; neither cancellation nor a failed join supplies them.
These are safety contracts for completed runs, not verified scheduling or recovery guarantees.

### `verified_rt/signal.rs`

- `TrustedNotify` (`external_body`)
  Trusted predicate: owns one concrete blocking one-shot signal.
  Justification: backed by `std::sync::Mutex` and `Condvar`.
  Downstream callers: none on the verified path (`AuthorityCell` uses `Wakeup`;
  retained for harness use).

- `TrustedNotify::slot` (`uninterp spec`)
  Trusted predicate: names the `(ObjId, SeqNum)` slot tracked by the signal.
  Justification: spec-only identifier for the opaque runtime object.
  Downstream callers: `TrustedNotify::new` and legacy harness callers.

- `TrustedNotify::new` (`external_body`)
  Trusted predicate: constructs a signal tagged with the requested slot.
  Justification: concrete `Mutex`/`Condvar` allocation is outside Verus.
  Downstream callers: legacy harness only.

- `TrustedNotify::wait` (`external_body`)
  Trusted predicate: blocks until the signal fires.
  Justification: concrete blocking semantics live in `std::sync`.
  Downstream callers: none on the verified path (retained for harness use).

- `TrustedNotify::notify_one` (`external_body`)
  Trusted predicate: wakes one waiter on the signal.
  Justification: concrete wakeup semantics live in `std::sync`.
  Downstream callers: none on the verified path (retained for harness use).

- `Wakeup` (`external_body` struct), `id` (`uninterp spec`), and `new`/`signal`/`wait` (`external_body`)
  Trusted predicate: `new` consumes a `wakeup_cap` and records its instance as `id`.
  Each instance has one `wakeup_cap`, so it has at most one `Wakeup`.
  `signal` requires that instance's `published` token, so publication precedes the wake.
  It returns `Signaled` evidence whose `id` is that instance.
  `wait` consumes the cell's one `wait_ticket` and returns a copy of the `published` token passed to `signal`.
  It completes only after `signal`; this ordering and its eventual completion form assumption A2.
  Justification: Tokio `Notify` performs the wake; notification delivery and executor scheduling remain progress assumptions.
  `wait` mints one persistent `published` token, which grants no authority.
  No `Wakeup` operation can create a permit or a capability.
  Downstream callers: `AuthorityCell`.

- `lost_wakeup` (`external_body`)
  Trusted predicate: requires `false` and panics.
  Justification: the post-wake take calls it when the real ready bit is clear.
  Verus proves that branch unreachable using the token that `wait` returns, so proving that this panic cannot occur depends on A2.
  Permit withdrawal remains guarded by the real bit and the authority-cell invariant.
  A broken wakeup therefore panics instead of producing a permit.
  The `unpublished_take_panics` smoke case forges a `published` token and checks that a take with a clear bit panics.
  Downstream callers: `AuthorityCell::take_published`.

- `Signaled` (verified tracked struct with a private ghost `id`)
  Trusted predicate: only `Wakeup::signal` creates it, and its `id` names the signaled wakeup's instance.
  The private field keeps other modules from constructing it.
  Justification: it records an external effect that Verus cannot observe.
  A receipt's type invariant requires that `id` equal the published instance, so a receipt cannot carry another wakeup's signal.
  It grants no authority and feeds no safety contract.
  Downstream callers: `AuthorityCell::publish_permit`.

### `verified_rt/authority_cell.rs`

`AuthorityCell` is a verified struct holding the TSM instance, an atomic ready bit, and a `Wakeup`.
The bit's atomic invariant owns the instance's `phase` token, and the bit is set exactly when the phase is `Ready`.
Publication is one atomic store that runs the publish transition and deposits the permit.
Consumption is one atomic swap; only a set bit lets it run the take transition and withdraw the permit.
A wakeup without a set bit cannot produce a permit.
On this path, only `Wakeup::signal` and `Wakeup::wait` call `Tracked::assume_new`; neither result can create a permit.
The returned permit's object, version, and authority identity follow from the TSM invariants.
Publication returns a `Receipt`: the `published` token that its atomic step mints and the `Signaled` evidence of the cell's own wakeup.
A receipt records that the cell was published and its taker was signaled; it cannot create a permit.
The taker awaits once: `begin_wait` issues the cell's single wait ticket, and `Wakeup::wait` consumes it.
`take_published` then swaps the bit; a set bit runs the take transition, and a clear bit calls `lost_wakeup`.
No verified function opts out of termination checking; `scripts/verus-check.sh` rejects `exec_allows_no_decreases_clause` and `assume_termination` in Rust sources outside `target/` and `third_party/`.

### `verified_rt/vdc/`

`Vdc` and `VdcState` name the controller and its proof state without classifying the whole component as trusted.
All controller operations, registration-history reasoning, and permit handoff are verified under the trusted specifications and key-model assumption below.
There are no `external_body` or `assume_new` annotations in `verified_rt/vdc/`.
Each execution run uses one VDC and only the history, allocated task IDs, handles, and completion evidence created within that run.
Single-run use remains a scope restriction, not a verified singleton property.
The API does not verify isolation between runs or reject mixing their histories and completion evidence.

`controller.rs` contains construction and task-ID allocation.
`history.rs` contains verified registration, completion accounting, and closure.
`controller.rs` also verifies cell creation and consumer-capability removal.
`cells.rs` verifies task handoff registration and terminal claims.
`registration.rs` contains task-input validation and slot specifications.
`register_initial_permissions` retains setup permissions in tracked state without creating notification entries.
Verified registration removes first-access permissions from that state exactly once; later accesses use predecessor cells.

`Vdc` is a verified struct with exclusively borrowed registration storage.
Workers retain their own cell handles and do not access the controller.
The map keeps one unclaimed successor per object; versions remain part of each cell's identity.
The standard-library `HashMap` uses `ObjId` keys, the shared `FxBuildHasher`, and vstd's existing collection specifications.
The external-body `new_map` builds it with `with_capacity_and_hasher`, which vstd does not specify, and ensures an empty map.
Those library specifications remain part of the trusted foundation.
`create_successor` and `claim_consumer` explicitly assume `vstd::std_specs::hash::obeys_key_model::<ObjId>()`.
This assumes deterministic hashing, agreement between runtime and logical equality, and cloning that preserves the value.
`ObjId` contains one `u64` field and derives `Hash`, `Eq`, and `Clone`.
The pinned Verus release does not prove this key-model property for custom types.
They also assume `vstd::std_specs::hash::builds_valid_hashers::<FxBuildHasher>()`, which vstd provides only for `RandomState`.
`FxHasher` is stateless and deterministic, so every hasher it builds hashes equal keys equally.

`Vdc::with_capacity` constructs empty tracked history explicitly and verifies its invariants; `Vdc::new` delegates with zero capacity.
`next_task_id_with_state` uses a checked sequential counter and updates the allocated-ID set in verified code.
Its allocation invariant places every issued ID below the next unused ID.
Exhaustion returns `None` without changing the counter or history.

`register_task_bundle_with_state` consumes the task allocation token and updates the open history.
`claim_task_cells` borrows that history to assemble the task's handoffs.
Its loop verifies agreement between each processed input, its cells, and their capabilities.
The registry invariant tracks the latest version for processed objects and the previous version for unprocessed objects.
Verified history updates then establish agreement for the complete task.

`create_successor` and `claim_consumer` are verified map operations under the key-model assumption above.
Their contracts establish the exact insertion or removal in the map's cell view.
An entry's type invariant binds its owned take capability to its cell's TSM instance.
Creation retains that capability and returns the publish capability.
Claiming removes the entry and transfers the existing capability, without minting a replacement.
`Vdc::cells_match` connects the concrete map to registered versions, setup authorities, terminal claims, and each pending cell's recorded identity.
Construction establishes this invariant; registration and collection preserve it.

`take_terminal_cell` verifies that closed registration has the object's final cell and removes its consumer capability.
It updates `claimed_terminal_objects` in checked proof code.
`collect_terminal_permit` requires the receipt that the last accessor's join recorded.
The receipt proves that the ready bit is set, so one atomic swap takes the permit without waiting.
Repeated claims for the same object are rejected.

### `verified_rt/state.rs`

`VdcState::finish` has no trusted body. It derives access counts from the
controller's private registration history and checks terminal ownership against
registered versions and authorities. Successful joins record completion tokens
in the same state, including for tasks with no access slots.

`VdcState` also records each created cell's instance id and the receipts that joined tasks return.
A completion enters `VdcState` only through `record_completion`, which requires receipts for the task's input slots above the initial version.
Registration hands out the recorded cell of each such slot, so these receipts belong to the same cells.
`join_with_state` passes this requirement on, so producers join first.
`lemma_prefix_published` shows that these receipts exist once every earlier task in the log has completed.

Both spawn variants record tasks in the controller's registration history.
Detached submission returns no handle or completion token to the caller, so it cannot by itself supply the completion evidence required by `finish`.
Callers supply input versions matching the controller's registered versions when spawning, and the final registered versions when collecting terminal permits.

### `verified_rt/task.rs`

The worker verifies invocation of the task body against its closure precondition.
Task determinism remains a workload assumption, not a postcondition of invocation.

The worker constructs `TaskCompletion` after applying writes to shared store state and publishing successor permits.
The private completion module makes `publish_successor_cells` the sole constructor.
It consumes matching application evidence and returns completion containing the task ID.
The completion also holds one receipt per successor cell, keyed by slot, so a task cannot complete without publishing every successor.

(`collect_authority_handles` is now verified — it is a recursive proof
function that clones task-local `Arc<ObjInvariant>` handles into positional
order. The prior `external_body` + `panic!` body is gone. No trust entry.)

### `verified_rt/store.rs`

- `InMemoryStore<V>` (`external_body` struct) and its `CommitStore` impl
  (plain Rust outside the `verus!` block)
  Trusted predicate: a DashMap-backed key/value store implementing the
  external `CommitStore` trait faithfully.
  Values are `Copy`, so reads and writes cannot run a user `Clone` that changes them.
  Justification: concrete store implementations are user-provided runtime
  code by design; the framework's trust in them is centralized in
  `StoreHandle` (above).
  Downstream callers: the direct harness and benchmarks.

### Test and benchmark harnesses

`tests/support/runtime.rs` supplies shared setup.
Runtime tests live in `tests/verified_runtime/`; benchmarks live in `benches/`.

Most smoke/benchmark setup and scheduling helpers are `external_body` drivers.
Their dynamic `TaskSpec` validation checks shape; it is not a proof of every
spawn precondition. They are measurement scaffolding outside checked caller
reasoning. The exception is `run_refinement_chain` and its `run_refinement_e2e`
entry: allocation, spawning, joins, closure, terminal collection, and loop invariants are verified. Only
`e2e_pool_store` construction is trusted and it has no ghost postconditions.

The refinement loop is a verified integration test: it spawns tasks accessing both `x` and `y`, then calls the production `finish_run` composition.
It also includes a task with no accesses, whose completion must still be recorded; the harness separately exercises a run with no tasks.
The resulting agreement covers object versions and completed task IDs; equality of values in shared store state depends on the [task contract and semantic argument](task-semantics.md).
Benchmark drivers that use the same spawn implementation still need to establish the completion and final-permit evidence before applying `finish`.

## Pessimistic liveness assumptions

`finish_run` in `verified_rt/liveness.rs` is the production composition theorem for a finite registered run.
It requires log-ordered handles for every registered task and a list containing each registered object's terminal slot exactly once.
Handles and controller state must belong to the same execution run, following the existing single-controller scope.
This API restriction is assumed; the contracts do not prove the origin of empty-access handles.
It closes registration, joins each task after deriving its input receipts from the completed prefix, and collects every terminal permit.
The no-panic pool hypothesis makes each returning join successful; the function then applies `VdcState::finish`.
Its returning output certifies completion of every registered task and object versions equal to `sequential_execution`.
It also returns the task results in join order, but does not prove equality of result values or storage values with serial execution.
Those value claims still need the separate task-semantic argument.
`completed_run` in `tests/verus/completion.rs` consumes the production contract for arbitrary finite input.
Negative callers omit the no-panic hypothesis, a task handle, or terminal-object coverage; mutations skip a join or terminal collection.
Verus checks this returning-result composition; eventual return remains the written argument below.

Consider a verified coordinator that registers tasks, closes the controller, joins each task with `join_with_state` after its producers, and collects every final permit.
Assume A1–A6 below, including `no_pool_job_panics()`.
Then every registered task completes, and every call that the coordinator makes returns.
Every join returns `Ok`, so the coordinator holds every premise of `VdcState::finish`.

| ID | Assumption | Boundary |
|---|---|---|
| A1 | The pool runs every submitted job, polls every woken future on its worker, and delivers each result to its join. No pool job panics (`no_pool_job_panics`) | `TrustedPool`, `PoolHandle::join`, Tokio `LocalSet` |
| A2 | A `Wakeup::wait` completes only after `signal` on the same wakeup, which makes the publication visible to the waiter. After that signal, the wait completes and its executor polls it again | `Wakeup`, Tokio `Notify`, the worker executor |
| A3 | Storage operations return | User-provided `CommitStore` |
| A4 | Task bodies return without blocking on other tasks | Application code |
| A5 | The coordinator never runs on a pool worker | Coordinator code, whose `join` calls block their thread |
| A6 | Submission, allocation, notification, and destruction finish normally | Pool submission, allocations, wakeups, and destructors of storage, callbacks and their captured values, task results, and store values |

Verus checks the following.
Each task completion carries one receipt per successor cell, and each receipt comes from the cell's atomic publication and a signal of its wakeup.
Each cell's TSM instance has one `wakeup_cap`, which `Wakeup::new` consumes, so the taker awaits the wakeup that publication signals.
Each cell is awaited at most once, and no verified function opts out of termination checking.
Every registered task is submitted, whether joinable or detached.
Registration gives each task the recorded cell of every input slot above the initial version.
Recording a completion requires receipts for the task's input slots, and `lemma_prefix_published` shows they exist after every earlier task completes.
Terminal collection does not block.

One step remains a written argument: a joined task finishes once its inputs are published and signaled.
The worker awaits only the predecessor cells from its registration; Verus does not track which cells a future awaits.
Its future suspends only at its input waits; its other steps are the body, storage operations, and verified code with checked termination.
Each wait returns by A2, whose ordering makes the swap see the set bit, so `lost_wakeup` does not run.
The body returns by A4 and storage by A3; A6 covers surrounding allocation, publication, and destruction.
A1 starts the future and delivers its result.

This claim excludes two cases.
A task that panics before publishing can leave later tasks on its objects and their joins waiting forever.
Detached tasks return no completion evidence, so their receipts never reach `VdcState`, and later tasks that read their outputs cannot be joined with `join_with_state`.

`Cargo.toml` pins Tokio 1.50.0 because A1 and A2 rely on its cross-thread `LocalSet` wakeup.
The `cross_worker_wakes` smoke case exercises that wakeup.

## Open trust-reduction work

Controller routing and token transfer are verified against vstd collection and atomic specifications.
Those foundational specifications, the `ObjId` key model, runtime scheduling, notification delivery, and reads and writes to shared store state remain trusted.
For the pessimistic runtime, establishing the premises of `lemma_task_value_refinement` from runtime evidence remains a conditional semantic argument under the explicit task/store assumptions, outside mechanization.

## Verification evidence

The former VDC state contract admitted a contradiction, so verification against it cannot substantiate correctness claims.
Use the repaired contracts and regression probes; the later fuel hint alone does not show that every earlier obligation depended on the contradiction.
Controller identity binding also does not prove that separately constructed controllers have unequal ghost IDs: the foreign-state probe rejects an unproved match.
Value claims remain conditional on the assumptions and induction in [task semantics](task-semantics.md).

### `verified_optimistic_rt/mod.rs`, `speculation.rs`, and `workers.rs`

`run_epoch` is a blocking, single-epoch example that reuses `TrustedPool`.
It uses `StoreHandle<S, Optimistic>`, not `StoreWitness` or `commit_effects`.
Storage implements `OptimisticCommitStore`; the `StoreHandle<S, Optimistic>` entry above lists the trusted storage operations.
`InMemoryOptimisticStore<V>` (`external_body` struct, with plain Rust trait impls) is the trusted sharded `HashMap` implementation in `verified_optimistic_rt/store.rs`.
Shared reads lock one shard; operations through `&mut self` use the shards without locking.
Each entry holds one object's value.
Every instance uses the same shard function, so a merge drains each epoch-local committed shard into the matching store shard.
Values are `Copy`, so reads and writes return exactly the stored value; other stores must preserve values themselves.
`reclaim_store` in `verified_optimistic_rt/workers.rs` is a trusted adapter for `Arc::try_unwrap`, which the pinned vstd does not specify.
It promises only that a successful unwrap returns the shared value; failure returns an error.
Callback invocation is verified and requires each callback's precondition for every `ReadView`.
The private execution evidence connects the callback's postcondition to the storage it read, its ordered writes, result, and task identity.
`ReadView::get` proves that it appends each read, and the evidence takes the read sequence from the view the callback left behind.
No read through the view can therefore be omitted; reads that bypass the view remain excluded only by assumption.
The evidence takes input values from the view at entry, so the proof never inspects the storage of the view the callback left behind.

The validator cannot change that evidence when it validates speculative output or replaces it with a retry.

Workers share the epoch-start store through `Arc`, and no commit changes it during speculation.
The validator commits into a caller-owned epoch-local committed store and merges it after recovering exclusive ownership of the store.
A retry runs on the validator and reads the epoch-local committed store before the store.
`catch_panic` in `verified_optimistic_rt/workers.rs` is a trusted adapter for `catch_unwind`; it promises only that a successful result is the closure's return value.
Each committed execution's read values must equal those left by the preceding commits.
The success contract exposes committed task completion.
It also states that final storage values result from applying the committed writes in input order.
Read-only and empty-access tasks have execution evidence even though they write no objects.

Callbacks must support execution at epoch start and during retries, read only through `ReadView::get`, and have no external effects or mutable store aliases.
Worker and retry failures join every speculation before returning.
Every error drops storage and leaves the committed prefix in the epoch-local committed store; storage panics have no rollback guarantee.
A storage panic can also unwind before later speculations join; those jobs finish on the pool and then release the store.
Equality with sequential results is proved for callbacks satisfying `deterministic_optimistic_task`; eventual completion remains outside the checked theorem.
The [optimistic epochs section](task-semantics.md#optimistic-epochs) states the remaining assumptions and the checked theorem.
