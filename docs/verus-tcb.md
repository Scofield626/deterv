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
- Unverified tasks, task no-bypass and termination, and `CommitStore`
  implementations remain trusted but are not part of this annotation inventory.

Final-value equality uses the [deterministic-task assumption](task-semantics.md#deterministic-task-assumption), no-bypass restriction, and faithful-storage assumptions.
Verus checks the value induction in `lemma_task_value_refinement`, from per-execution premises to reference outputs.
For the optimistic runtime, `EpochOutput::lemma_history_sequential` proves, for any tasks, that the committed history is `sequential` (`framework/spec/history.rs`).
`EpochOutput::lemma_serial_results` establishes those premises in Verus from each task's contract.
For the pessimistic runtime, `lemma_serial_values` establishes them in Verus from each joined worker's proof and the faithful-storage contract of `StoreHandle::apply`.
One trusted trait, `DeterministicRuntime` in `framework/spec/runtime.rs`, states the top-level result for both runtimes, and `theorems.rs` names both implementations.
Both runtimes take tasks that implement the trusted `Task` trait in `framework/spec/task.rs`; the postcondition of `Task::run` states the deterministic-task assumption.
Verus checks it for verified tasks; the unchecked harness adapter `Unchecked` assumes it.

## Summary of TSM-refactor trust changes

| Item | Before | After |
|---|---|---|
| `assume(false)` in `authority_cell.rs` | 2 | 0 |
| `materialize_issued_*` escape hatches | 2 | 0 |
| `pending_take_caps` ghost-map apparatus | ~600 LOC | deleted |
| `AuthorityCell` outer struct | `external_body` trusted shell | verified struct with SM instance |
| `AuthorityCell::new` | `external_body` constructor | verified constructor |
| Former coordinator permit pool | ghost permit pool | deleted; initial permits stay in coordinator-owned `VdcState` |

## Counting trusted lines

`scripts/verus-line-count.sh` runs the `line_count` tool shipped with Verus and prints Trusted, Spec, Proof, and Exec lines for each file.
Trusted lines are the code an auditor must read: trusted operations, assumptions, reference models, and top-level theorem statements.
The Trusted column counts two kinds of lines.
It counts every line of a file that carries `#![cfg_attr(verus_keep_ghost, verus::trusted)]` after its module documentation.
It also counts `external_body`, `assume_specification`, and `assume` lines in any file, which the tool detects without a marker.
Lemmas inside trusted files count as proof, so the two theorems in `theorems.rs` count as Spec and Proof lines.
The code carries no item-level `verus::trusted` markers and no `$line_count$` comments.

Trusted files are `framework/types.rs`, `framework/spec/{versions,sequential,task,history,runtime}.rs`, `theorems.rs`, `verified_rt/pool.rs`, both runtime `store.rs` files, and `shared/*.rs`.
The tool counts only code inside `verus!`, so the plain Rust in `shared/{commit_store,fxhash,worker_pool}.rs` and other `#[verifier::external]` items are missing from the count.
The script fails when a `#[verifier::external]` item sits outside a trusted file and does not include one.

Some trusted spec still lives in files that also hold verified code, so the count omits it.
An auditor reads these items as well:

- `framework/store.rs`: the `StoreWitness` accessors, the external `CommitStore` trait specifications, the store identity and value views, and `holds_writes`, which `apply` ensures.
- `framework/gsm.rs`: `well_formed` and `head`, which `VdcState::finish` names.
- `verified_rt/spec.rs`: `final_state`, `terminal_matches`, the `TerminalPermits` views, and `values_after_log` and `log_versions`, which the pessimistic `initial` and `values` name.
- `verified_rt/refinement.rs`: the statement of `VdcState::finish`, and `handle_tasks`, which `tasks` names.
- `verified_rt/vdc/spec.rs`: `VdcState::wf`, `VdcState::view`, `VdcView`, `version_after`, and the accessors that `finish` names.
- `verified_rt/runtime.rs`: `Runtime::wf`, `state`, `store_view`, `inputs`, `same_inputs`, and `spawned`, and the contracts of `new`, `next_task_id`, `spawn`, `spawn_detached`, `join`, and `store`, which define the log, task inputs, and completed tasks.
  The spawn contracts name `spawn_requires` in `verified_rt/task/spec.rs` and `registered_task` in `verified_rt/vdc/spec.rs`.
- `verified_rt/signal.rs`: `TrustedNotify::slot` and the `Wakeup` instance view `id`.
- `verified_rt/liveness.rs`: the `DeterministicRuntime` implementation's `ready`, `initial`, `tasks`, `results`, and `values`, and the extra postconditions of `Runtime::finish`.
- `verified_rt/task/mod.rs`: the `TaskHandle` accessors `task`, `store`, `auth_ids`, `versions`, `inputs`, and `result`, which `spawned`, `spawn`, `join`, and `tasks` name.
- `verified_optimistic_rt/mod.rs`: the `EpochOutput` completion, history, result, and storage views.
- `verified_optimistic_rt/spec.rs`: the committed-execution predicates and history projection behind those views.
- `verified_optimistic_rt/validator.rs`: the `run_epoch` contract.
- `verified_optimistic_rt/liveness.rs`: the `DeterministicRuntime` implementation's `ready`, `initial`, `tasks`, `results`, and `values`, and the extra postconditions of `Runtime::finish`.
- `verified_optimistic_rt/refinement.rs`: the statements of `EpochOutput::lemma_history_sequential` and `EpochOutput::lemma_serial_results`.
- `verified_optimistic_rt/speculation/spec.rs`: `invoked_as`, the view definition, and the `no_panic` assumption.
- `verified_optimistic_rt/speculation/mod.rs`: the `ReadView` state and read views that `invoked_as` names.
- `framework/proof/task.rs`: the statement of `lemma_task_value_refinement`.

A planned `spec_t/` directory will move these items into trusted files, so the count will include them.

The list omits the crate-internal controller and task contracts, such as `Vdc::with_capacity`, `next_task_id_with_state`, `close`, `join_with_state`, and `collect_terminal_permit`; the `Runtime` contracts above are verified against them.
It also omits `agrees` in `verified_rt/spec.rs`, `VdcState::registered_outputs`, and the `TaskHandle` views `task_id` and `outputs`, which the listed `Runtime` contracts establish.
They establish premises of `VdcState::finish` and `Runtime::finish`; the verified refinement test discharges those premises on a concrete run.
The list also omits `committed` in `verified_rt/task/spec.rs` and `TaskHandle::wf` and `committed`: `finish` proves its value postconditions from them, so they need not be trusted.

## Inventory

### `framework/store.rs`

- `StoreHandle<S, ReadWrite>::id` (`uninterp spec`)
  Identifies the immutable handle, without exposing a mutable view of store contents.
  Application witnesses preserve this identity until release checks the intended store.

- `StoreHandle<S, ReadWrite>::apply` (`external_body`)
  Trusted predicate: applies concrete writes to the runtime store and creates a
  `Tracked<StoreWitness<S::Value>>` (via `Tracked::assume_new` inside this
  trusted body) that binds the application to its store, task, and writes.
  Because the witness type has no other constructor, `commit_effects` cannot
  return without the physical write actually running.
  The witness's `store_map()` claim is stated only for keys occurring **once** in `writes`: an
  unconditional claim would be self-contradictory (hence unsound) for
  duplicate keys, and `writes` comes from an arbitrary user task body, so
  uniqueness cannot be required.
  Duplicated keys have no stored-value guarantee in the witness.
  The witness also records the handle identity, task ID, exact ordered write vector, and a historical snapshot of the borrowed input permits.
  This snapshot does not duplicate permit ownership.
  Application requires ownership of the declared permits and write authorization; the underlying `CommitStore` interface is unchanged.
  `apply` also ensures `holds_writes` for every borrowed permit: at the permit's next version, its object holds its last write, or its value at the permit's version if `writes` skips it.
  This is the faithful-storage assumption, stated with `value_at`, so a later task's held read returns this value.
  Two applications at one permit version would contradict it, so `apply` is `pub(super)`, visible only in `framework/`, where its one call is in `commit_effects`.
  That call consumes the permits and advances each one; permits are linear and versions only advance, so each next version receives one claim.
  `apply` requires `no_overflow`, so each next version exists.
  No runtime proof uses `store_map` any more; `tests/verus/task_semantics.rs` and the `application/stale_application` mutation still name it.
  Justification: `CommitStore::store_apply` is an external runtime effect.
  Downstream callers: `framework/commit.rs::commit_effects`, whose postcondition passes `holds_writes` to the pessimistic worker.

- `StoreWitness<V>` (`external_body` tracked struct) and its metadata accessors
  (`uninterp spec`)
  Trusted predicate: a ghost token attesting to store contents after a write;
  created only by `apply`.
  Downstream callers: `CommittedEffects::release` and pessimistic successor publication.
  These verified consumers require application evidence; a version-only contract is insufficient.

- `StoreHandle<S, ReadWrite>::read` (`external_body`)
  Trusted predicate: returns the runtime store's current concrete value for one
  object.
  Justification: `CommitStore::store_read` is an external runtime effect.
  Downstream callers: framework helpers and runtime tests that read through a
  `ReadWrite` handle.

- `StoreHandle<S, ReadWrite>::value_at` (`uninterp spec`) and `read_held` (`external_body`)
  Trusted predicate: under a held permit, `read_held` returns the object's value at that permit's authority and version.
  The exclusive permit fixes the version while it is held, so repeated reads agree.
  The authority distinguishes runs on one store, whose versions restart.
  `holds_writes`, which `apply` ensures, relates each version's value to the previous one.
  Justification: `CommitStore::store_read` is an external runtime effect.
  Downstream callers: `TaskStore::get`, whose value is the view's `state()` entry.

- `StoreHandle<S, Optimistic>` operations (`external_body`) and `values` (`uninterp spec`)
  Trusted predicate: `read` returns an object's current value, and `contains` reports whether the object has a value.
  `write` changes only the stated object's value, and `clear` removes every object.
  `merge` moves every object from the epoch-local committed store into the store, replacing existing values, and leaves the source empty.
  Distinct handles share no state, so writing the epoch-local committed store leaves the store's values unchanged.
  Justification: `OptimisticCommitStore` extends `CommitStore` with exclusive-access operations; both are external runtime effects.
  `contains` and mutating operations take `&mut self`, so implementations need no locks, and `values` changes only under exclusive ownership.
  Downstream callers: `run_epoch`, `ReadView::get`, and `validate_reads`.

`TaskStore::get` is verified against `TaskView::get` and checks declared access before using the trusted read above.
Its read set is its declared objects, since `get` rejects every other object.
`run` borrows the view mutably, so the worker checks `access()` against the task's objects again after `run`; the check cannot fail.
`reject_access` is a trusted, unconditionally panicking failure shell.
See [task semantics](task-semantics.md) for assumptions about access to shared store state, including through captured references.

### `framework/spec/task.rs`: the task contract

`TaskView` and `Task` are trusted interfaces, like VNR's `Dispatch`.
`TaskView::get` returns `state().get(object)`, leaves `state()` unchanged, and adds `object` to `reads()`.
`TaskStore` and `ReadView` implement it, and Verus checks their `get` against it.
`Task::run` returns the `semantics` of the view's entry state, and every state that agrees with it on the objects read has the same semantics.
Verus checks this for verified tasks; for an unverified task, such as one wrapped by the harness's `Unchecked`, it is the deterministic-task assumption.
`task_semantics` is a definition that the theorems name.

The traits replace two closure contracts and the ghost semantics that callers passed with them:

| Before | After |
|---|---|
| `deterministic_body(body, semantics)` (`Runtime::spawn`, `spawn_detached`): every `body.ensures((view,), out)` for `view: &TaskStore` has `semantics(view.inputs())` with result `out.0` and writes `out.1@` | `Task::run`'s result and writes clauses for every view, with `body.semantics(..)` and `state()` |
| `deterministic_optimistic_task(task, semantics)` (`run_epoch_to_completion`, `lemma_serial_results`): the same for every fresh `ReadView`, plus `reads_determine_output(semantics, view.values(), read_set(final(view).reads()))` | `Task::run`'s three clauses; runtimes still pass fresh views |
| `forall view: body.requires((view,))` (`Runtime::spawn`, `spawn_detached`) and `forall j, view: tasks@[j].requires((view,))` (`run_epoch`, `run_epoch_to_completion`) | none; `run` has no precondition |
| `Ghost(semantics)`, and `semantics.len() == tasks.len()` for a sequence | `body.semantics(..)` and `task_semantics(tasks)` |
| `handle.result() == semantics(old(self).inputs(view)).result` | `handle.result() == body.semantics(old(self).inputs(view)).result` |
| results and storage equal `sequential_outputs(initial, semantics)` | the same over `task_semantics(tasks)` |

`run` must meet its contract on any view, not only a fresh one.
Exec code cannot observe `reads()`, and earlier reads only enlarge the read set, so a task that meets the contract on fresh views meets it on all views.
Pessimistic tasks now also state read coverage, which the pessimistic value proof uses.
`invoke_task` changed with them: its `requires` on the closure is gone, and its `Some` result satisfies `call_ensures(T::run::<ReadView<S>>, (task, r), output)` where it satisfied `task.ensures((r,), output)`.

### `framework/spec/runtime.rs` and `theorems.rs`: the top-level result

`DeterministicRuntime<V, Pending>` is the one statement both runtimes prove, in the style of VNR's `NodeReplicatedT`.
Its `finish` requires `ready(pending)` and ensures that `results(done)` are the results of `sequential_outputs(initial(pending), tasks(pending))` and that `values(done)` is `values_after` of those outputs.
Each implementation defines `ready`, `initial`, `tasks`, `results`, and `values`, so an auditor reads those definitions with the trait:

| Runtime | `Pending` | `ready` | `initial` | `tasks` | `results`, `values` |
|---|---|---|---|---|---|
| `verified_rt::Runtime<S>` | handles in log order, terminal slots | the old `finish` precondition, with `spawned` per handle | `values_after_log(.., 0)`: each object's value at `INITIAL_VERSION` | `handle_tasks`: each handle's `task()` | the joined results; `values_after_log(.., log.len())`, each object's value at its final version |
| `verified_optimistic_rt::Runtime<'a, S>` | the store, the tasks | the old `run_epoch_to_completion` precondition | the store's values | `task_semantics(tasks)` | `result_values`, `storage_values` |

`theorems.rs` holds two empty proof functions; each holds only if the named type implements the trait for all its parameters, and Verus checks that implementation's `finish` against the trait.
`deterministic` is the `implements`-style marker they ensure.

The pessimistic `ready` is the old `finish` precondition, with `spawned` per handle, which also checks the handle's store and authorities; `spawn` ensures it.
The optimistic `ready` is the old `run_epoch_to_completion` precondition.
Both `finish` methods keep their old postconditions as extra ones.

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
  A Tokio notification wakes idle queue receivers; registration precedes the queue check and ends before the job runs to prevent lost wakeups.
  A worker waiting for jobs can still catch a wakeup while one of its local futures runs, which delays that job until the future yields.
  Closing the queue wakes all receivers, and awaiting each `LocalSet` drains its tasks.
  Factories cross threads with `Send`; futures remain on the thread that constructs them.
  This avoids [Verus issue #2323](https://github.com/verus-lang/verus/issues/2323) without disabling lifetime checks.
  Downstream callers: verified spawn paths and harness setup.

- `PoolHandle<T>` (`external_body`) and `predicate` (`uninterp spec`)
  Trusted predicate: owns the one-shot result receiver for one submitted task.
  Justification: wraps the existing bounded Crossbeam result channel.
  Downstream callers: task joins.

- `no_pool_job_panics` (`uninterp spec`)
  Trusted predicate: no job submitted to any pool in the program panics, including its factory, its future, and the pool code that runs them.
  Jobs include verified code, such as `speculate`; Verus does not rule out a panic there, and such a panic falsifies the predicate.
  Verus never proves it; success clauses use it as a hypothesis.
  Both `Runtime::finish` implementations require it for their completion contracts.
  Absence of panic does not establish termination.
  Downstream callers: `PoolHandle::join`, `TaskHandle` join methods, `run_epoch`, and both `Runtime::finish` implementations.

- `TrustedPool::submit` (`assume_specification`)
  Trusted predicate: requires the factory precondition and binds successful handle results to a future satisfying the factory postcondition.
  Each successful result must also satisfy that future's predicate.
  Justification: channel delivery, factory execution, future polling, and panic transport remain trusted.
  Downstream callers: `Runtime::spawn`.

- `TrustedPool::submit_detached` (`assume_specification`)
  Trusted predicate: requires the factory precondition and returns `Submitted` evidence.
  Any value satisfying the evidence predicate satisfies the predicate of a future that the factory may return, as for `submit`.
  It provides no completion evidence.
  Justification: the same queue and local-executor implementation as joinable submission.
  Downstream callers: detached runtime scheduling.

- `Submitted<T>` (`external_body`) and `predicate` (`uninterp spec`)
  Trusted predicate: evidence that the pool accepted one detached factory; it carries no result.
  Justification: only `submit_detached` creates it, so neither `spawn_task_impl` nor `Runtime::spawn_detached` can skip submission.
  Downstream callers: `spawn_task_impl`, `Runtime::spawn_detached`.

- `PoolHandle::join` (`assume_specification`)
  Trusted predicate: successful results satisfy the handle predicate; errors provide no completion evidence.
  If `no_pool_job_panics()` holds and the join returns, the result is `Ok`.
  Justification: consuming the result receiver returns a future's output at most once.
  Workers drive each `LocalSet` until its tasks complete and never abort a job, so an error means that the job's factory or future panicked.
  Dropping a handle detaches its task rather than aborting it.
  Downstream callers: verified `TaskHandle` join methods and the optimistic validator.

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
  It returns a `Receipt` containing that token, so the receipt names the signaled instance.
  `wait` consumes the cell's one `wait_ticket` and returns a copy of the `published` token passed to `signal`.
  It completes only after `signal`; this ordering and its eventual completion form assumption A2.
  Justification: Tokio `Notify` performs the wake; notification delivery and executor scheduling remain progress assumptions.
  `wait` returns one persistent `published` token, which grants no authority.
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

- `Receipt` (verified tracked struct with a private publication token)
  Trusted predicate: only `Wakeup::signal` creates it, after signaling the wakeup that matches the supplied token.
  The private field keeps other modules from constructing it.
  Justification: it records an external effect that Verus cannot observe.
  Its instance identity comes directly from the publication token.
  Downstream callers: `AuthorityCell::publish_permit` and terminal-permit collection.

### `verified_rt/authority_cell.rs`

`AuthorityCell` is a verified struct holding the TSM instance, an atomic ready bit, and a `Wakeup`.
The bit's atomic invariant owns the instance's `phase` token, and the bit is set exactly when the phase is `Ready`.
Publication is one atomic store that runs the publish transition and deposits the permit.
Consumption is one atomic swap; only a set bit lets it run the take transition and withdraw the permit.
A wakeup without a set bit cannot produce a permit.
On this path, only `Wakeup::wait` calls `Tracked::assume_new`; its result cannot create a permit.
The returned permit's object, version, and authority identity follow from the TSM invariants.
Publication returns a `Receipt` that holds the atomic publication token and can only be created by signaling the cell's own wakeup.
A receipt records that the cell was published and its taker was signaled; it cannot create a permit.
The taker awaits once: `begin_wait` issues the cell's single wait ticket, and `Wakeup::wait` consumes it.
`take_published` then swaps the bit; a set bit runs the take transition, and a clear bit calls `lost_wakeup`.
No verified function opts out of termination checking; `scripts/verus-check.sh` rejects `exec_allows_no_decreases_clause` and `assume_termination` in Rust sources outside `target/` and `third_party/`.

### `verified_rt/vdc/`

`Vdc` and `VdcState` name the controller and its proof state without classifying the whole component as trusted.
All controller operations, registration-history reasoning, and permit handoff are verified under the trusted specifications and key-model assumption below.
`controller.rs` has two `external_body` items, `ExFxBuildHasher` and `new_map`, and no `assume_new`.
Each `Runtime` owns one VDC and its history, so only task handles can pass from one run to another.
`join` and `finish` assume their handles come from the same runtime; the contracts do not check the origin of empty-access handles.

`controller.rs` contains construction and task-ID allocation.
`history.rs` contains the verified registration and closure steps that update `VdcState`.
`controller.rs` also verifies cell creation and consumer-capability removal.
`cells.rs` verifies task handoff registration and terminal claims.
`task_spec.rs` contains task-input validation.
`spec.rs` contains the task-input, dependency-slot, and registered-view specifications, plus `VdcState` and its transitions; `proof.rs` contains the lemmas.
`register_initial_permissions` retains setup permissions in tracked state without creating notification entries.
Verified registration removes first-access permissions from that state exactly once; later accesses use predecessor cells.

`Vdc` is a verified struct with exclusively borrowed registration storage.
Workers retain their own cell handles and do not access the controller.
The map keeps one unclaimed successor per object; versions remain part of each cell's identity.
The standard-library `HashMap` uses `ObjId` keys, the shared `FxBuildHasher`, and vstd's existing collection specifications.
`ExFxBuildHasher` is an external type specification that lets verified code name `FxBuildHasher`; it states no properties.
The external-body `new_map` builds it with `with_capacity_and_hasher`, which vstd does not specify, and ensures an empty map.
Those library specifications remain part of the trusted foundation.
`create_successor` and `claim_consumer` explicitly assume `vstd::std_specs::hash::obeys_key_model::<ObjId>()`.
This assumes deterministic hashing, agreement between runtime and logical equality, and cloning that preserves the value.
`ObjId` contains one `u64` field and derives `Hash`, `Eq`, and `Clone`.
The pinned Verus release does not prove this key-model property for custom types.
They also assume `vstd::std_specs::hash::builds_valid_hashers::<FxBuildHasher>()`, which vstd provides only for `RandomState`.
`FxHasher` is stateless and deterministic, so every hasher it builds hashes equal keys equally.

`Vdc::with_capacity` constructs empty tracked history explicitly and verifies its invariants; `Runtime::new` calls it.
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
Claiming removes the entry and transfers the existing capability, without creating a replacement.
`Vdc::cells_match` connects the concrete map to registered versions, setup authorities, terminal claims, and each pending cell's recorded identity.
Construction establishes this invariant; registration and collection preserve it.

`take_terminal_cell` verifies that closed registration has the object's final cell and removes its consumer capability.
It updates `claimed_terminal_objects` in checked proof code.
`collect_terminal_permit` requires the receipt that the last accessor's join recorded.
The receipt proves that the ready bit is set, so one atomic swap takes the permit without waiting.
Repeated claims for the same object are rejected.

### `verified_rt/refinement.rs`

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
Callers supply input versions matching the controller's registered versions when spawning, and the final registered versions when finishing.

### `verified_rt/runtime.rs`

`Runtime` owns the pool, the store, the controller, its `VdcState`, and the setup `Authorities`.
Callers see `wf()`, `state()`, and `store_view()`; no caller passes a controller, its state, or authorities.
`wf()` is `state().wf()` and `agrees()`.
`agrees()` holds the facts that callers maintained before: `Vdc::cells_match`, `Vdc::allocations_wf`, `Authorities::wf`, and agreement between each recorded authority ID and its handle.
`Runtime::new` establishes it from an empty controller, fresh authorities, and their initial permits; every other operation preserves it.
`new` ensures `store_view()` is the given store, and `store()` returns it.
`inputs(obj_versions)` is open: the store's values at the first-occurrence versions, under `state().auth_ids()`.
Every mutating operation ensures `same_inputs(old(self))`: the same store and recorded authority IDs.
A caller previously knew this because it passed the same store and authorities to each spawn.
`TrustedPool::new` and `shutdown` are outside Verus, so callers construct the pool and shut it down in the closure passed to `into_pool`.

`finish_run` became `Runtime::finish`; `vdc` and `state` below are the runtime's controller and state.

| `finish_run` clause | `Runtime::finish` clause |
|---|---|
| requires `vdc.cells_match(state)`, `state.wf()` | requires `self.wf()` |
| requires not closed, `no_pool_job_panics()`, handle coverage, terminal coverage | the same over `self.state()` |
| ensures `vdc.cells_match(state)`, `state.wf()` | ensures `self.wf()` |
| ensures `vdc.next_id() == old(vdc).next_id()` | none; the counter is private, and `self.wf()` keeps `allocations_wf`, its only use |
| ensures closed, unchanged log and registered versions, `completed() == log_task_ids(log)`, `terminal_matches`, `final_state == sequential_execution(log)`, one result per handle | the same over `self.state()` |
| none; `finish_run` took no store or authorities | ensures `self.same_inputs(old(self))` |

The other contracts that this file lists as trusted moved the same way:

- `spawn_task` and `spawn_task_detached` became `Runtime::spawn` and `spawn_detached`.
  The old `spawn_requires(vdc, state, authorities, ..)` is now `self.wf()` and `spawn_requires(self.state(), ..)`.
  `cells_match`, `state.wf()`, `authorities.wf()`, and `genesis_auth_ids_agree` moved into `wf`; the last became `agrees`'s authority agreement plus `spawn_requires`'s clause that each accessed object has a recorded authority.
  `wf` also holds `allocations_wf` and authority agreement for unaccessed objects, which every runtime satisfies.
  The old `registered_task(vdc, .., state, ..)` is now `self.wf()` and `registered_task(old(self).state(), self.state(), ..)`; its `cells_match` and `next_id` clauses moved as in `finish`.
  The result clause `semantics(task_inputs(*store, authorities.handles, view))` became `semantics(old(self).inputs(view))`.
  The removed `task_inputs` took each object's authority ID from its handle; `inputs` takes it from `state().auth_ids()`.
  For every accessed object the two agree: `spawn_requires` records an authority for it, and `agrees` matches that authority to the handle.
  `inputs` names `store_view()`, so the spawn result is stated over the runtime's own store, as `task_inputs(*store, ..)` was.
- `TaskHandle::join_with_state(state)` became `Runtime::join`, with the same clauses over `self.state()` and `self.wf()`, plus `same_inputs`.
  `join_with_state` and `collect_terminal_permit` are now crate-internal; `Runtime::join` and `Runtime::finish` call them.
- `Vdc::next_task_id_with_state` is exposed as `Runtime::next_task_id`, with the same clauses over `self.state()` and `self.wf()`, plus `same_inputs`.
  Its frame on the controller's pending cells is dropped; the cells are private, and `wf` keeps `cells_match`.

### `verified_rt/task/`

The worker invokes the task on its `TaskStore`, whose `state()` holds the store's values at the held versions.
The postcondition of `run` gives the task's result; for unverified tasks it is the deterministic-task assumption.

The worker constructs `TaskCompletion` after applying writes to shared store state and publishing successor permits.
The private completion module, `task/completion.rs`, makes `publish_successor_cells` the sole constructor.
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
entry: runtime construction, allocation, spawning, `Runtime::finish`, and loop invariants are verified. Only
`e2e_pool_store` construction is trusted and it has no ghost postconditions.

The refinement loop is a verified integration test: it spawns tasks accessing both `x` and `y`, then calls `Runtime::finish`.
It also includes a task with no accesses, whose completion must still be recorded; the harness separately exercises a run with no tasks.
The resulting agreement covers object versions, completed task IDs, and serial results and stored values; the value part rests on the [task contract and storage assumptions](task-semantics.md).
Benchmark drivers that use the same spawn implementation still need to establish the completion and final-permit evidence before applying `finish`.

Unverified closures become tasks through `Unchecked<F>` in `tests/support/runtime.rs`, the harness's one task adapter.
Its `semantics` is `uninterp spec`, and its `run` is `external_body`.
Trusted predicate: the closure returns its unspecified semantics on the view's state, and its reads determine those semantics.
This is the deterministic-task assumption; before, the `external_body` harness passed `Ghost::assume_new()` semantics and skipped `deterministic_body`.
The closure reads through `Reader`, an `external_body` struct around the view's `get` with no contract.
Downstream callers: the smoke tests, the optimistic smoke test, and both benchmark drivers.
Verified code must not construct `Unchecked`: it would gain `Task::run`'s postcondition without proof.

### `verified_optimistic_rt/validator.rs`, `mod.rs`, `speculation/`, and `workers.rs`

`run_epoch` is a blocking, single-epoch example that reuses `TrustedPool`.
It uses `StoreHandle<S, Optimistic>`, not `StoreWitness` or `commit_effects`.
Storage implements `OptimisticCommitStore`; the `StoreHandle<S, Optimistic>` entry above lists the trusted storage operations.
`InMemoryOptimisticStore<V>` (`external_body` struct, with plain Rust trait impls) is the trusted sharded `HashMap` implementation in `verified_optimistic_rt/store.rs`.
Shared reads lock one shard; operations through `&mut self` use the shards without locking.
Each entry holds one object's value.
Every instance uses the same shard function, so a merge drains each epoch-local committed shard into the matching store shard.
Values are `Copy`, so reads and writes return exactly the stored value; other stores must preserve values themselves.
`reclaim_store` in `verified_optimistic_rt/workers.rs` is a trusted adapter for `Arc::try_unwrap`, which the pinned vstd does not specify.
It returns the shared value, and it panics if another owner remains.
Each job drops its `Arc` clone before its join returns, and the validator keeps no other clone, so no other owner remains after the joins.
Verus does not check that the validator holds the last `Arc`; this is a written argument.
The adapter's postcondition describes the value after a normal return; it proves neither exclusive ownership nor absence of this panic.
For example, an extra validator `Arc` clone would still verify but make reclamation panic.
`Task::run` has no precondition.
`invoke_task` in `verified_optimistic_rt/speculation/mod.rs` is a trusted adapter that invokes a task once under `catch_unwind`.
When `run` returns, `invoke_task` returns its output with the postcondition that Verus derives for a direct call, `call_ensures(T::run::<ReadView<S>>, ..)`.
After a panic, including a panic in a storage read through the view, it returns `None`.
`no_panic(task)` (`uninterp spec`) states that no execution of `task` panics; a returning `invoke_task` then returns `Some`.
Task termination is a separate assumption.
Such a call also runs the verified `ReadView::get` and `read_layered`; Verus does not rule out a panic there, and such a panic falsifies the predicate.
Verus never proves `no_panic`; success clauses use it as a hypothesis.
The optimistic `Runtime::finish` requires both no-panic predicates to establish `run_epoch`'s success.
`run_epoch`'s completion contract on `Ok` and `EpochOutput::lemma_serial_results` do not depend on either predicate.
The private execution evidence connects the task's postcondition to the storage it read, its ordered writes, result, and task identity.
`ReadView::get` proves that it appends each read, and the evidence takes the read sequence from the view the task left behind.
No read through the view can therefore be omitted; reads that bypass the view remain excluded only by assumption.
The evidence takes input values from the view at entry, so the proof never inspects the storage of the view the task left behind.

The validator cannot change that evidence when it validates speculative output or replaces it with a retry.

Workers share the epoch-start store through `Arc`, and no commit changes it during speculation.
The validator commits into a caller-owned epoch-local committed store and merges it after recovering exclusive ownership of the store.
A retry runs on the validator and reads the epoch-local committed store before the store.
Each committed execution's read values must equal those left by the preceding commits.
As traces, the committed executions form a history; `lemma_history_sequential` states that it is sequential and that storage holds its replay.
The success contract exposes committed task completion.
It also states that final storage values result from applying the committed writes in input order.
Read-only and empty-access tasks have execution evidence even though they write no objects.

Tasks must support execution at epoch start and during retries, read only through the view's `get`, and have no external effects or mutable store aliases.
Worker and retry failures join every speculation before returning.
Every error drops storage and leaves the committed prefix in the epoch-local committed store; storage panics have no rollback guarantee.
A storage panic on the validator can also unwind before later speculations join; those jobs finish on the pool and then release the store.
Equality with sequential results is proved from each task's `Task::run` contract.
The [optimistic epochs section](task-semantics.md#optimistic-epochs) states the remaining assumptions and the checked theorem.

#### Optimistic liveness

Verus proves that, when no pool job panics and no input task panics, `run_epoch` can return only `Ok`.
The private `commit_next` contract states the useful progress step: a successful returning call advances a committed prefix of length `i` to length `i + 1`.
It consumes the next job handle, joins its speculation, validates or retries once, and commits the accepted execution.
Under the no-panic hypotheses, a returning call is `Ok`.
It extends the sequential history through `lemma_append` and establishes storage values for the extended prefix.
The validator's loop composes these steps and drains later joins after a failure.
The mutation `tests/mutations/optimistic/skipped_retry.patch` fails a stale task instead of retrying it, and Verus rejects it.
The `missing_completion` mutation tests the step's prefix-advancement obligation.

The runtime completion theorem, the optimistic `Runtime::finish` in `verified_optimistic_rt/liveness.rs`, composes completion with serial results for generic storage, results, and tasks.
It calls `run_epoch`, derives `Ok` from the no-panic hypotheses, and applies `EpochOutput::lemma_serial_results`, which uses each task's contract.
Its contract exposes completed tasks, exact serial results and storage values, and the emptied epoch-local committed store.
The proof follows the runtime calls: `commit_next` advances each prefix, `run_epoch` composes those steps, and `finish_epoch` establishes completion.
`lemma_serial_results` then establishes equality with serial execution, and `finish` exposes the combined contract to callers.
This proves what a returning call produces; it does not prove eventual return or scheduling fairness.

That `run_epoch` returns at all is a written argument from the assumptions below.
The verified loops consume finite task, read, or write sequences.
The validator retries each stale task at most once, so an epoch of `n` tasks makes at most `2n` task executions.
This bound follows structurally from one submitted execution and at most one retry per task; Verus does not maintain a global execution counter.
The remaining calls that can wait include submission, allocation, joins, task executions, storage operations, and destruction.
Destruction includes tasks, their outputs, and panic payloads.
Submission uses `try_send` on an unbounded queue, so it does not wait for speculation to finish.
The pool sends one result per capacity-one channel, so delivery does not need an earlier receive.
A speculation has no `.await` and invokes its task once; its task, storage, and destruction calls terminate under B2 and B3.
Absence of panic alone does not establish termination or fair execution.

| ID | Assumption | Boundary |
|---|---|---|
| B1 | Fair execution gives each runnable speculation job and the validator execution steps, and delivers each completed result to its join. No other job on the pool blocks its worker thread indefinitely. For `Ok`: no pool job anywhere in the program panics (`no_pool_job_panics`). | `TrustedPool`, Tokio `LocalSet`, `PoolHandle::join`; verified job code (`submit_speculation`'s closure, `speculate_shared`, `speculate`); other jobs that share the pool |
| B2 | Each task execution returns or panics, without waiting for another task. Dropping a task, its output, or a panic payload returns. | Application tasks; destructors of the task result type `R` and the store value type `S::Value`; panic payloads of tasks and storage reads |
| B3 | Each storage operation, including the drop of the store after an error, returns or panics. | `OptimisticCommitStore` implementation |
| B4 | For `Ok`: no input task panics (`no_panic`), including in its storage reads. | Application tasks and storage reads; verified `ReadView::get` and `read_layered` |
| B5 | The validator never runs on a pool worker. `PoolHandle::join` blocks the calling thread, so a validator on the only worker of `pool` would wait for speculation jobs that never run. | Caller of `run_epoch` |
| B6 | For `Ok`: submission, allocation, trusted storage operations, and destructors outside `invoke_task` finish normally. Reclamation has only the validator's remaining `Arc`, as argued above. | `TrustedPool::submit` and `WorkerPool::execute`; trusted storage operations; `reclaim_store`; allocation and destruction |

Verus does not rule out a panic in verified code, for example through `Vec::with_capacity(usize::MAX)` or the `Vec::push` in `ReadView::get`.
Such code still verifies, and a panic in the verified code of B1 or B4 makes the epoch return `Err`.
As a runtime check, the smoke test in `tests/verified_runtime/optimistic.rs` runs this code, including a stale retry, and unwraps each epoch result.

Under B1's no-panic pool hypothesis, joins do not panic; their eventual return follows from runnable-job execution and result delivery.
B6 supplies normal completion of the surrounding submission, allocation, storage, and destruction operations.
Reclamation also relies on the written last-owner argument above; its ownership condition is not a verified precondition of `reclaim_store`.

The conditional completion theorem is therefore: for a finite epoch of `n` tasks, assume all `run_epoch` preconditions and B1–B6.
The precondition requires an empty epoch-local committed store.
Then `run_epoch` eventually returns `Ok`.
If the tasks also satisfy their `Task::run` contract, the no-bypass restriction, and faithful storage, results and final storage equal serial execution.
Every task commits once in input order, and the epoch makes at most `2n` task executions.

The written induction starts with the empty committed prefix.
At prefix `i < n`, B1 schedules the next speculation; B2 and B3 make its task, storage, and destruction calls terminate.
B6 covers the surrounding allocation and submission operations.
B1 then delivers the completed result, so the next join returns.
Validation either accepts its initial execution or runs one terminating retry against the stable prefix.
No commit races with that retry, so it needs no further validation.
The verified `commit_next` contract then advances the prefix to `i + 1` without changing earlier commits.
After `n` steps, all handles have joined; the last-owner argument and B6 permit reclamation and merging to finish normally.
The verified `finish_epoch` contract establishes `completed`, and `EpochOutput::lemma_serial_results` gives the serial results and storage values.
For `n = 0`, the empty epoch-local committed store makes finalization preserve the initial values.
`conditional_serial_completion` in `tests/verus/optimistic_contract.rs` uses the optimistic `Runtime::finish` contract for arbitrary finite input, including empty input.
The eventuality induction, fairness, and last-owner argument remain outside Verus; no temporal logic or additional trusted annotation is introduced.

## Pessimistic liveness assumptions

`Runtime::finish` in `verified_rt/liveness.rs` provides the runtime completion theorem for a finite registered run.
It requires log-ordered handles for every registered task and a list containing each registered object's terminal slot exactly once.
Handles must come from the same runtime.
`spawned` checks each handle's registered successor cells, store, and authorities; beyond that, the origin of empty-access handles is assumed.
It closes registration, joins tasks in log order under a frontier invariant, and collects every terminal permit.
The no-panic pool hypothesis makes each returning join successful; the function then applies `VdcState::finish` and `lemma_serial_values`.
Its returning output certifies completion of every registered task and object versions equal to `sequential_execution`.
It also returns the task results in join order, and they and the stored values equal sequential execution of the tasks' specifications.
`completed_run` in `tests/verus/completion.rs` uses the `Runtime::finish` contract for arbitrary finite input.
Negative callers omit the no-panic hypothesis, a task handle, or terminal-object coverage; mutations skip a join or terminal collection.
Verus checks this returning-result composition; eventual return remains the written argument below.

Consider a verified coordinator that registers tasks, closes the controller, joins each task after its producers, and collects every final permit, as `Runtime::finish` does.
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
| A6 | Submission, allocation, notification, and destruction finish normally | Pool submission, allocations, wakeups, and destructors of storage, tasks and their captured values, task results, and store values |

The argument reduces completion of the whole log to progress of one task, the frontier.
`frontier(log, done)` is the earliest log position whose task is not in `done`, or the log length when every task is done.
`lemma_frontier_monotone` shows that a growing done set never moves the frontier back, and that completing the frontier task moves it forward.
Workers can complete tasks out of order, so one completion can move the frontier past several positions.
For example, if T1, T2, T3, and T5 have completed, the frontier is T4, and completing T4 moves it to T6.
`frontier_skips_done_tasks` in `tests/verus/completion.rs` checks this example at 0-based positions 3 and 5.
`Runtime::finish` applies these lemmas to the recorded completed set `state().completed()`, which each join extends by the joined task.

Frontier progress states that the frontier task eventually completes.
Verus checks its first part: every task up to and including the frontier has a receipt for each input above the initial version.
We call `q` the level of a cell produced by the task at position `q`.
`lemma_producer_level` shows that each input's producer, the last earlier task that accesses its object, has a lower level than its consumer.
That producer precedes the frontier, so it has completed, and `lemma_prefix_published` finds its receipt.
The second part, that a task with published inputs finishes, is the written argument below, under A1–A6.

The `Runtime::finish` join loop is the induction.
Its checked invariant keeps the join index at or below the frontier of the recorded completed set.
Each join records the joined task, so after one join per logged task every task has completed.

Verus checks the following.
Each task completion carries one receipt per successor cell, and each receipt comes from the cell's atomic publication and a signal of its wakeup.
Each cell's TSM instance has one `wakeup_cap`, which `Wakeup::new` consumes, so the taker awaits the wakeup that publication signals.
Each cell is awaited at most once, and no verified function opts out of termination checking.
Every registered task is submitted, whether joinable or detached.
Registration gives each task the recorded cell of every input slot above the initial version.
Recording a completion requires receipts for the task's input slots, and `lemma_prefix_published` shows they exist after every earlier task completes.
Terminal collection does not block.

One step remains a written argument: a joined task finishes once its inputs are published and signaled.
This is the second part of frontier progress; `Runtime::join` and the internal `join_with_state` require the receipts, so the step applies to every joined task.
The worker awaits only the predecessor cells from its registration; Verus does not track which cells a future awaits.
Its future suspends only at its input waits; its other steps are the body, storage operations, and verified code with checked termination.
Each wait returns by A2, whose ordering makes the swap see the set bit, so `lost_wakeup` does not run.
The body returns by A4 and storage by A3; A6 covers surrounding allocation, publication, and destruction.
A1 starts the future and delivers its result.

This claim excludes two cases.
A task that panics before publishing can leave later tasks on its objects and their joins waiting forever.
Detached tasks return no completion evidence, so their receipts never reach `VdcState`, and later tasks that read their outputs cannot be joined with `Runtime::join`.

`Cargo.toml` pins Tokio 1.50.0 because A1 and A2 rely on its cross-thread `LocalSet` wakeup.
The `cross_worker_wakes` smoke case exercises that wakeup.

## Open trust-reduction work

Controller routing and token transfer are verified against vstd collection and atomic specifications.
Those foundational specifications, the `ObjId` key model, runtime scheduling, notification delivery, and reads and writes to shared store state remain trusted.
Both runtimes' value theorems rest on the task and storage assumptions; for the pessimistic runtime, faithful storage is the `holds_writes` postcondition of `StoreHandle::apply`.
That `apply` runs once per permit version rests on its visibility and its one call in `commit_effects`, as the `StoreHandle::apply` entry argues; a points-to style `apply` that updates a value carried by each permit would remove that argument.

## Verification evidence

The former VDC state contract admitted a contradiction, so verification against it cannot substantiate correctness claims.
Use the repaired contracts and regression probes; the later fuel hint alone does not show that every earlier obligation depended on the contradiction.
Controller identity binding also does not prove that separately constructed controllers have unequal ghost IDs: the foreign-state probe rejects an unproved match.
Value claims remain conditional on the assumptions and induction in [task semantics](task-semantics.md).
