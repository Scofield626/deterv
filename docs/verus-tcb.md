# Verified Runtime TCB Inventory

This file is the repo-specific trust inventory for the current Verus proof
surface. It lists every `external_body`, `assume_specification`, and
`uninterp spec` in the framework, the verified runtimes, `distributed/versioned_dependency/`, and `distributed/proxy/`, along with the exact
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

Trusted files are `framework/types.rs`, `framework/spec/{sequential,task,history,runtime}.rs`, `theorems.rs`, `verified_rt/pool.rs`, both runtime `store.rs` files, `distributed/versioned_dependency/link.rs`, and `shared/*.rs`.
The tool counts only code inside `verus!`, so the plain Rust in `shared/{commit_store,fxhash,worker_pool}.rs` and other `#[verifier::external]` items are missing from the count.
The script fails when a `#[verifier::external]` item sits outside a trusted file and does not include one.

Some trusted spec still lives in files that also hold verified code, so the count omits it.
An auditor reads these items as well:

- `framework/store.rs`: the `StoreWitness` accessors, the external `CommitStore` trait specifications, the store identity and value views, `holds`, `holds_all`, and `holds_initial`, and `holds_writes`, which `apply` ensures.
- `verified_rt/spec.rs`: `state_after` and `tasks_of`, which the pessimistic `init_state`, `final_state`, and `tasks` name.
- `verified_rt/vdc/spec.rs`: `VdcState::wf`, `VdcState::view`, `VdcView`, `version_after`, and the accessors that `finish` names.
- `verified_rt/runtime.rs`: `is_open`, `state`, `store_view`, and `spawned_tasks`, and the contracts of `new`, `next_task_id`, `spawn`, `spawn_detached`, and `store`, which define the log and its tasks.
  The spawn contracts name `spawn_requires` and `registered_task` in `verified_rt/vdc/spec.rs`.
- `verified_rt/deterrt.rs`: the `DeterRtModel` admission views and `DeterRt::prepare` contract; `Local` and `Proxy` implement them using the existing allocation paths. `PreparedTask` submission adds no trusted operation.
- `verified_rt/signal.rs`: the `Wakeup` instance view `id`.
- `verified_rt/liveness.rs`: the `DeterministicRuntime` implementation's `tasks`, `init_state`, `final_state`, and `wf`, and the extra postconditions of `Runtime::finish`.
- `verified_optimistic_rt/mod.rs`: the `EpochOutput` completion, history, and result views.
- `verified_optimistic_rt/spec.rs`: the committed-execution predicates and history projection behind those views.
- `verified_optimistic_rt/validator.rs`: the `run_epoch` contract.
- `verified_optimistic_rt/runtime.rs`: the contracts of `new` and `submit`, and the `DeterministicRuntime` implementation's `tasks`, `init_state`, `final_state`, and `wf`, and the extra postconditions of `Runtime::finish`.
- `verified_optimistic_rt/refinement.rs`: the statements of `EpochOutput::lemma_history_sequential` and `EpochOutput::lemma_serial_results`.
- `verified_optimistic_rt/speculation/spec.rs`: `invoked_as`, the view definition, and the `no_panic` assumption.
- `verified_optimistic_rt/speculation/mod.rs`: the `ReadView` state and read views that `invoked_as` names.
- `framework/proof/task.rs`: the statement of `lemma_task_value_refinement`.
- `distributed/proxy/`: `ends_committed`, `carries`, `has_initial_permits`, `setup_ok`, and `event_ok`, the views `store_view` and `auth_ids`, and the contracts of `Proxy::new`, `run`, `request`, `reply`, and `deliver`, which state what a proxy accepts and what a join of a transaction's handle returns.

A planned `spec_t/` directory will move these items into trusted files, so the count will include them.

The list omits the crate-internal controller and task contracts, such as `Vdc::with_capacity`, `Vdc::next_task_id`, `VdcState::close`, and `join_with_state`; the `Runtime` contracts above are verified against them.
It also omits `agrees` in `verified_rt/spec.rs`, `Runtime::handles_match_log`, `VdcState::registered_outputs`, and the `TaskHandle` views: `wf` names them, but `new` establishes `wf` and every operation preserves it, so a caller needs no fact they state.
The list also omits `committed` in `verified_rt/task/spec.rs`: `finish` proves its value postconditions from it, so it need not be trusted.

## Inventory

### `framework/store.rs`

- `StoreHandle<S, ReadWrite>::id` (`uninterp spec`)
  Identifies the wrapped instance, without exposing a mutable view of its contents.
  Application witnesses preserve this identity until release checks the intended store, and `holds` names an instance by it.

- `holds` (`uninterp spec`)
  Trusted predicate: `holds(instance_id, slot, auth_id)` states that the instance with that identity has, as its bytes for the slot's object, the object's `value_at` that authority and the slot's version.
  No operation ensures its negation, so the fact is permanent in the logic; it describes the bytes only while the permit is at that version.
  Each use requires a permit at that version; the object's own permit is linear and its version only advances, so under it a stale fact has no use.
  Assumption: only `apply` and `update_with_fetched` under an object's permit write its bytes, and one run at a time uses the instances of a store; a second authority for the same object would write those bytes under its own permit.

- `StoreHandle<S, ReadWrite>::new` (`external_body`)
  Trusted predicate: the wrapped instance holds every object's initial version, for every authority (`holds_initial`).
  The instance a run starts on defines the initial values: `value_at` an authority's initial version is that instance's bytes when the run first uses the object.
  Each `new` handle has its own `value_at` and holds every authority's initial versions, so one permit read at two `new` stores gets two values that no contract relates.
  Assumption: a run's authorities are used only at the one `new` instance the run starts on and at the store's other instances, each created with `instance` or `genesis`.
  After a run leaves an object's last version at another instance, this instance's bytes for it are an earlier version, and a later run on this instance starts from them.
  Justification: the body only wraps the store; the claim is the definition of the run's initial state.
  Downstream callers: `Runtime::new`, which requires it of its store, and `genesis`.

- `StoreHandle<S, ReadWrite>::instance` (`external_body`)
  Trusted predicate: the new handle has the same `value_at` as this one.
  Nothing relates its identity to this instance's, so it holds no version, not even an initial one, until `update_with_fetched` writes one.
  Assumption: the wrapped store is another physical store, with no other handle.
  Downstream callers: `tests/verus/versioned_dependency.rs`.

- `StoreHandle<S, ReadWrite>::genesis` (`external_body`)
  Trusted predicate: the new handle has the same `value_at` as this one and holds the initial version of each object under its authority in `auth_ids`.
  It requires `holds_initial` of this instance, which only `new` ensures, so it copies only a `new` instance.
  Assumption: the wrapped store is another physical store with no other handle; at the call, its bytes for each object of `auth_ids` equal that `new` instance's, and the object's authority in `auth_ids` has not written it at any instance; they stay equal until that authority first writes it.
  After the run writes an object at the `new` instance, a later run's authority starts on those bytes there, while the copy still has the first ones.
  If the copy held that authority's initial version, or could be copied under it, Verus would prove equal two reads that return different bytes; `tests/verus/genesis.rs` rejects both.
  Downstream callers: the setup of every proxy but the first, whose instance `new` wraps; either gives the `holds` clause of `setup_ok`, which `Proxy::new` requires.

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
  `apply` also ensures `holds_writes` over its borrowed permits: at each permit's next version, the store holds the object, whose value is its last write, or its value at the permit's version if `writes` skips it.
  This is the faithful-storage assumption, stated with `value_at`, so a later task's held read returns this value.
  A skipped object keeps its bytes, so `apply` requires the store to hold every permit's version (`holds_all`).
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
  Trusted predicate: under a held permit, at a store that holds the permit's version, `read_held` returns the object's value at that permit's authority and version.
  Without the `holds` precondition, an instance that never received the version would return its own bytes as that value.
  The exclusive permit fixes the version while it is held, so repeated reads agree.
  `read_held` requires a well-formed permit, so `auth_id` is the token's authority, and checks the `obj` label, not the object's authority handle; callers pass permits whose `obj` label `init_obj_invariant` set and `commit_one` kept.
  Another object's initial permit, relabeled, would meet the `holds` precondition at a `new` store and read this object's bytes, which change when the object's own permit commits.
  The authority distinguishes runs on one store, whose versions restart.
  `holds_writes`, which `apply` ensures, relates each version's value to the previous one.
  Justification: `CommitStore::store_read` is an external runtime effect.
  Downstream callers: `TaskStore::get`, whose value is the view's `state()` entry.

- `StoreHandle<S, ReadWrite>::update_with_fetched` (`external_body`)
  Trusted predicate: writes one object's value under its borrowed permit, after which the store holds the permit's version.
  It requires the value to be the object's `value_at` that version, so it changes this instance's bytes and no value; two updates at one version write the same bytes.
  It also requires a well-formed permit and the object's authority handle, whose constant names the object and the permit's authority; `commit_one` has the same requirement.
  A permit's `obj` field is a ghost label, so without the handle a permit of another object, relabeled, would write this object's bytes.
  Justification: `CommitStore::store_apply` with one write is an external runtime effect.
  No task performs the write, so the store receives `TaskId::MAX`, the one task id that `Vdc::next_task_id` never allocates and `Proxy::run` refuses; no contract observes that refusal.
  Downstream callers: `RemoteSlot::take` in `distributed/versioned_dependency/`.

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

`DeterministicRuntime<S, T>` is the one statement both runtimes prove, in the style of VNR's `NodeReplicatedT`.
`S` is the type of the store that tasks read and write, and `init_state()` and `final_state()` are its states.
Its `finish` requires `wf()` and ensures that the results are those of `sequential_outputs(init_state(), task_semantics(tasks()))`, and that `final_state()` is `values_after` of those outputs.
A task that panics makes `finish` panic, so every return satisfies this postcondition; no no-panic hypothesis appears.
Each implementation defines the four views, so an auditor reads those definitions with the trait:

| Runtime | `tasks` | `init_state` | `final_state` | `wf` |
|---|---|---|---|---|
| `verified_rt::Runtime<S, T>` | the tasks of the handles, in log order | `state_after(.., 0)`: each object's value at `INITIAL_VERSION` | `state_after(.., log.len())`: each object's value at its final version | `is_open()` and `handles_match_log()`: one handle per logged task |
| `verified_optimistic_rt::Runtime<'a, S, T>` | the in-flight epoch's tasks | the store's values | the store's values | the epoch-local committed store is empty |

`theorems.rs` holds two empty proof functions; each holds only if the named type implements the trait for all its parameters, and Verus checks that implementation's `finish` against the trait.
`deterministic` is the `implements`-style marker they ensure.
The pessimistic `finish` also ensures completion of every logged task; the optimistic one keeps `wf` and empties `tasks`, so the next epoch starts from `final_state`.
The optimistic `submit` seals a full epoch as `finish` does and returns its results with the same postcondition.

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
  Verus never proves it; success clauses use it as a hypothesis, and no `Runtime` contract names it.
  Absence of panic does not establish termination.
  Downstream callers: `PoolHandle::join`, `TaskHandle` join methods, and `run_epoch`.

- `propagate_panic` (`external_body`)
  Trusted predicate: `ensures false`, so a call never returns.
  Justification: its body panics with the failed job's message.
  Downstream callers: both `Runtime::finish` implementations, after a failed join or epoch.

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
The final theorem requires successful completion evidence; neither cancellation nor a failed join supplies it.
These are safety contracts for completed runs, not verified scheduling or recovery guarantees.

### `verified_rt/signal.rs`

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
  Downstream callers: `AuthorityCell::publish_permit`.

### `verified_rt/authority_cell.rs`

`AuthorityCell` is a verified struct holding the TSM instance, an atomic ready bit, and a `Wakeup`.
The bit's atomic invariant owns the instance's `phase` token, and the bit is set exactly when the phase is `Ready`.
Each cell belongs to one store, a constant of that invariant, which also states that the store holds the slot while the bit is set.
`publish_permit` requires the store to hold the slot when it sets the bit; `take_published` reads the fact from the invariant in the swap that clears the bit and returns it with the permit.
Publication is one atomic store that runs the publish transition and deposits the permit.
Consumption is one atomic swap; only a set bit lets it run the take transition and withdraw the permit.
A wakeup without a set bit cannot produce a permit.
On this path, only `Wakeup::wait` calls `Tracked::assume_new`; its result cannot create a permit.
The returned permit's object, version, and authority identity follow from the TSM invariants.
Publication returns a `Receipt` that holds the atomic publication token and can only be created by signaling the cell's own wakeup.
A receipt records that the cell was published and its taker was signaled; it cannot create a permit.
The taker awaits once: in `wait`, `begin_wait` issues the cell's single wait ticket, and `Wakeup::wait` consumes it.
`take_published` then swaps the bit; a set bit runs the take transition, and a clear bit calls `lost_wakeup`.
`wait_and_take` is `wait` followed by `take_published`.
No verified function opts out of termination checking; `scripts/verus-check.sh` rejects `exec_allows_no_decreases_clause` and `assume_termination` in Rust sources outside `target/` and `third_party/`.

### `verified_rt/vdc/`

`Vdc` and `VdcState` name the controller and its proof state without classifying the whole component as trusted.
All controller operations, registration-history reasoning, and permit handoff are verified under the trusted specifications and key-model assumption below.
`controller.rs` has two `external_body` items, `ExFxBuildHasher` and `new_map`, and no `assume_new`.
Each `Runtime` owns one VDC, its history, and the handles of the tasks it spawns, so no handle passes from one run to another.

`controller.rs` verifies construction, task-ID allocation, cell creation, and consumer-capability removal.
`cells.rs` verifies task registration: the handoff cells and the `VdcState` update.
`task_spec.rs` contains task-input validation.
`spec.rs` contains the task-input and registered-view specifications, plus `VdcState` and its transitions; `proof.rs` contains the lemmas.
`Runtime::new` and `VdcState::record_initial_permits` retain setup permissions in tracked state without creating notification entries.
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
`Vdc::next_task_id` uses a checked sequential counter and updates the allocated-ID set in verified code.
Its allocation invariant places every issued ID below the next unused ID.
Exhaustion returns `None` without changing the counter or history.

`Vdc::register_task` consumes the task allocation token, assembles the task's handoffs, and then updates the open history.
Its loop verifies agreement between each processed input, its cells, and their capabilities.
The registry invariant tracks the latest version for processed objects and the previous version for unprocessed objects.
Verified history updates then establish agreement for the complete task.

`create_successor` and `claim_consumer` are verified map operations under the key-model assumption above.
Their contracts establish the exact insertion or removal in the map's cell view.
An entry's type invariant binds its owned take capability to its cell's TSM instance.
Creation retains that capability and returns the publish capability.
Claiming removes the entry and transfers the existing capability, without creating a replacement.
`Vdc::cells_match` connects the concrete map to registered versions, setup authorities, and each pending cell's recorded identity and store, and states `holds_initial` of that store.
`Runtime::new` establishes this invariant; registration, which creates every cell for that store, preserves it.

### `verified_rt/refinement.rs`

`lemma_serial_values` reads each task's input versions from access counts over the controller's private registration history.

Successful joins record completion tokens in `VdcState`, including for tasks with no access slots.
`VdcState` also records each created cell's instance id and the receipts that joined tasks return.
A completion enters `VdcState` only through `record_completion`, which requires receipts for the task's input slots above the initial version.
Registration hands out the recorded cell of each such slot, so these receipts belong to the same cells.
`join_with_state` passes this requirement on, so producers join first.
`lemma_prefix_published` shows that these receipts exist once every earlier task in the log has completed.

Both spawn variants record tasks in the controller's registration history.
Detached submission returns no handle or completion token to the caller, so it cannot by itself supply the completion evidence required by `finish`.
Callers supply input versions matching the controller's registered versions when spawning.

### `verified_rt/runtime.rs`

`Runtime<S, T>` owns the pool, the store, the controller, its `VdcState`, the setup `Authorities`, and one handle per spawned task, which holds the task.
No caller passes a controller, its state, authorities, or handles.
`is_open()` is `state().wf()`, an open controller, and `agrees()`: `Vdc::cells_match` for the runtime's store, `Vdc::allocations_wf`, and agreement between each recorded authority ID and its object's handle.
`wf()` adds `handles_match_log()`: one handle per logged task, carrying the run's store and authorities and the task's registered successor cells.
`new` establishes `wf()`; `spawn` and `next_task_id` preserve it, and `spawn` appends its task to `tasks()` without changing `init_state()`.
`spawn_detached` keeps only `is_open()`: its task has no handle, so `finish` is unavailable afterwards.
`TrustedPool::new` and `shutdown` are outside Verus, so callers construct the pool and shut it down in the closure passed to `into_pool`.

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

### `framework/versioned_dependency.rs` and `distributed/versioned_dependency/`

`VersionedDependency` in `framework/versioned_dependency.rs` is the contract for passing one slot's permit from the store that releases it to the store that takes it; both implementations and `relay` are verified against it, so it adds no trust entry.
`can_release` and `can_take` say which stores a dependency accepts: a cell accepts its own store, and a remote slot accepts a store whose value for the slot is the one its link carries.
`AuthorityCell` implements it inside one store: `release` is `publish_permit`, and `take` is `take_published` on the result of `wait`.
`RemoteSlot` in `distributed/versioned_dependency/mod.rs` implements it between two stores: `release` sends the value that `read_held` returns with the permit, and `take` calls `update_with_fetched` with the object's authority handle, which the slot holds.
A remote dependency is two relays, from the producer's cell into the remote slot and from the remote slot into the consumer's cell, so the consumer takes from a cell of its own store and the worker and `lemma_serial_values` need no store argument.
`update_with_fetched` cannot write an absent value, so a remote slot cannot carry one: its release sends nothing for an absent value, and its consumer waits.

- `Link<T>` (`external_body` struct), `predicate` (`uninterp spec`), and `new`/`send`/`receive` (`external_body`), in `distributed/versioned_dependency/link.rs`
  Trusted predicate: `new` fixes the link's predicate; `send` requires it of the message, and `receive` returns a message that satisfies it.
  A message may contain tracked values, as a pool result contains a `TaskCompletion`; a remote slot's messages contain a `Permit`.
  Assumptions: a received message was sent on this link; a sent message is received at most once, so its tracked values are not duplicated; neither node crashes.
  A second receive of one sent message would give a second permit and lets Verus prove false; the queue blocks it, and a network transport must suppress duplicates.
  Messages may be delayed, reordered, or never received: the predicate is a fact about the message alone, so it holds at any later time, and a lost message only makes its consumer wait.
  Justification: the channel is a Crossbeam queue inside one process; a link between machines must keep the same assumptions.
  Over TCP, they must also hold across a reconnect: a sender that resends a message whose acknowledgment was lost would duplicate its permit.
  Downstream callers: `RemoteSlot::release` sends, and the destination node receives before it relays.
  A proxy also sends requests on a `Link<Request>`, whose messages have no tracked value; several proxies send on one link.

`tests/verus/versioned_dependency.rs` runs two tasks on one object, first on one instance of a store and then on two, with a relay at each instance; the second task reads the first one's write in both.
Its rejected callers and the `versioned_dependency` mutations name the obligation each fails in `scripts/verus-negative-tests.sh` and in each patch's `# expect:` line.
Rust's move check rejects the `second_take` mutation: a single take rests on `Ready` not being copyable, together with the link's trusted at-most-once receipt.

### `distributed/proxy/`

A `Proxy` owns one store instance and runs forwarded transactions on it with the unchanged pessimistic worker. Its `DeterRt::prepare` implementation in `runtime.rs` builds the task's cells and returns a `PreparedTask`. `Proxy::run` calls the generic `deterrt::spawn`, then adapts the shared `TaskHandle` to its existing return type. The local backend uses the same prepared-task submission path.
`run` ensures `ends_committed`: a join of the returned handle gives the task's result on its inputs and the `committed` fact that the single-node worker proves.
No `requires` of `run` mentions `hints`, and `event_ok`, which `deliver` requires of each event, names no slot and no other event, so the claim holds for any hints and any arrival order.
A wrong hint, a second claimant of a capability, or an absent value leaves a transaction waiting or stops it; none gives it a wrong value.

Each claim returns the slot table's cell for the slot and keeps every other cell (`contains_pair`, `submap_of`), and the table holds each cell's only take and publish capability until its claim, so no claim can return a second one; no contract states that a second claim returns `None`.
A transaction that stops drops the capabilities it claimed and the permits it carried, so later transactions on those slots wait; entries are never removed.

- `assume(obeys_key_model::<ObjKey>())` in `SlotTable::touch` and `put`, in `slots.rs`
  Assumption: hashing is deterministic, runtime and logical equality agree, and cloning preserves the value, for the pair of `ObjId` and `SeqNum`; both derive `Hash`, `Eq`, and `Clone` over one `u64` field.
  The table uses the standard library's default hasher, which vstd specifies, so it needs no hasher assumption.

No node loop exists yet; an unverified shell that calls `deliver` is trusted to pass only a request that `requests[id].receive()` returned, a reply that `links[id].receive()` returned, and a transaction with its initial permits.
The claim does not cover liveness, crashes, duplicate delivery, the coordinator's version assignment, or the cluster's `DeterministicRuntime`.

### Test and benchmark harnesses

`tests/support/runtime.rs` supplies shared setup.
Runtime tests live in `tests/verified_runtime/`; benchmarks live in `benches/`.

Most smoke/benchmark setup and scheduling helpers are `external_body` drivers.
Their dynamic `TaskSpec` validation checks shape; it is not a proof of every
spawn precondition. They are measurement scaffolding outside checked caller
reasoning. The exception is `run_refinement_chain` and its `run_refinement_e2e`
entry: runtime construction, allocation, spawning, `Runtime::finish`, and loop invariants are verified. Only
`e2e_pool_store`, which builds the pool and the raw store, is trusted and it has no ghost postconditions;
the verified driver wraps the store with `StoreHandle::new`.

The refinement loop is a verified integration test: it spawns tasks accessing both `x` and `y`, then calls `Runtime::finish`.
It also includes a task with no accesses, whose completion must still be recorded; the harness separately exercises a run with no tasks.
The resulting agreement covers registered versions, completed task IDs, and serial results and stored values; the value part rests on the [task contract and storage assumptions](task-semantics.md).

In `tests/verified_runtime/proxy_e2e.rs`, `setup`, `t1_then_t2`, and `second_claimant` are verified: Verus checks every handler precondition in them, and that T2 reads 11 and leaves 22 if x starts at 10.
`start`, `arrive`, and `run_proxy_e2e` are `external_body`: they build the pool and both stores, choose the arrival orders, and compare results, and nothing checks that the stores they pass start with x = 10.

`tests/verified_runtime/deterrt.rs` is an executable test shell with the same setup boundary. It uses `deterrt::spawn` with both `Local` and `Proxy`, compares a four-task chain's results, and exercises two remote transfers followed by a same-proxy dependency. It adds no distributed refinement theorem.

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
`merge_exclusive` in `verified_optimistic_rt/workers.rs` is a trusted adapter for `Arc::get_mut`, which the pinned vstd does not specify.
It merges the epoch-local committed store into the shared store, and it panics if another owner remains.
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
Such a call also runs the verified `ReadView::get`; Verus does not rule out a panic there, and such a panic falsifies the predicate.
Verus never proves `no_panic`; success clauses use it as a hypothesis.
The optimistic `Runtime::finish` needs neither: it re-raises a failed epoch's panic.
`run_epoch`'s completion contract on `Ok` and `EpochOutput::lemma_serial_results` do not depend on either predicate.
The private execution evidence connects the task's postcondition to the storage it read, its ordered writes, result, and task.
`ReadView::get` proves that it appends each read, and the evidence takes the read sequence from the view the task left behind.
No read through the view can therefore be omitted; reads that bypass the view remain excluded only by assumption.
The evidence takes input values from the view at entry, so the proof never inspects the storage of the view the task left behind.

The validator cannot change that evidence when it validates speculative output or replaces it with a retry.

Workers share the epoch-start store through `Arc`, and no commit changes it during speculation.
The validator commits into a caller-owned epoch-local committed store and merges it after recovering exclusive ownership of the store.
A retry runs on the validator and reads the epoch-local committed store before the store.
Each committed execution's read values must equal those left by the preceding commits.
As traces, the committed executions form a history; `lemma_history_sequential` states that it is sequential.
The success contract exposes committed task completion.
It also states that the store ends at that history's replay, the committed writes applied in input order.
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

The runtime completion theorem, the optimistic `Runtime::finish` in `verified_optimistic_rt/runtime.rs`, composes completion with serial results for generic storage, results, and tasks.
`submit` queues each task in the in-flight epoch; once it holds `epoch_size` tasks, `submit` seals it and returns its results, and `finish` seals a partial one.
Sealing runs `run_epoch` on the runtime's shared store, re-raises an `Err` through `propagate_panic`, and applies `EpochOutput::lemma_serial_results`, which uses each task's contract.
Its contract exposes exact serial results and storage values for the in-flight epoch, and the next epoch starts from the final state.
The proof follows the runtime calls: `commit_next` advances each prefix; `run_epoch` composes those steps to establish completion and then merges the commits into the store.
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
| B1 | Fair execution gives each runnable speculation job and the validator execution steps, and delivers each completed result to its join. No other job on the pool blocks its worker thread indefinitely. For `Ok`: no pool job anywhere in the program panics (`no_pool_job_panics`). | `TrustedPool`, Tokio `LocalSet`, `PoolHandle::join`; verified job code (`submit_epoch`'s closure, `speculate_shared`, `speculate`); other jobs that share the pool |
| B2 | Each task execution returns or panics, without waiting for another task. Dropping a task, its output, or a panic payload returns. | Application tasks; destructors of the task result type `R` and the store value type `S::Value`; panic payloads of tasks and storage reads |
| B3 | Each storage operation, including the drop of the store after an error, returns or panics. | `OptimisticCommitStore` implementation |
| B4 | For `Ok`: no input task panics (`no_panic`), including in its storage reads. | Application tasks and storage reads; verified `ReadView::get` |
| B5 | The validator never runs on a pool worker. `PoolHandle::join` blocks the calling thread, so a validator on the only worker of `pool` would wait for speculation jobs that never run. | Caller of `run_epoch` |
| B6 | For `Ok`: submission, allocation, trusted storage operations, and destructors outside `invoke_task` finish normally. Reclamation has only the validator's remaining `Arc`, as argued above. | `TrustedPool::submit` and `WorkerPool::execute`; trusted storage operations; `merge_exclusive`; allocation and destruction |

Verus does not rule out a panic in verified code, for example through `Vec::with_capacity(usize::MAX)` or the `Vec::push` in `ReadView::get`.
Such code still verifies, and a panic in the verified code of B1 or B4 makes the epoch return `Err`.
As a runtime check, the smoke test in `tests/verified_runtime/optimistic.rs` runs this code, including a stale retry, and unwraps each epoch result.

Under B1's no-panic pool hypothesis, joins do not panic; their eventual return follows from runnable-job execution and result delivery.
B6 supplies normal completion of the surrounding submission, allocation, storage, and destruction operations.
The merge also relies on the written last-owner argument above; its ownership condition is not a verified precondition of `merge_exclusive`.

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
The verified `run_epoch` contract establishes `completed` and leaves the store at the replayed history, and `EpochOutput::lemma_serial_results` gives the serial results and values.
For `n = 0`, the empty epoch-local committed store makes finalization preserve the initial values.
`sealed_epochs` in `tests/verus/optimistic_contract.rs` seals two epochs through one `Runtime`; the second reads the first one's write.
The eventuality induction, fairness, and last-owner argument remain outside Verus; no temporal logic or additional trusted annotation is introduced.

## Pessimistic liveness assumptions

`Runtime::finish` in `verified_rt/liveness.rs` provides the runtime completion theorem for a finite registered run.
It requires only `wf()`: the runtime holds one handle per logged task.
It closes registration and joins tasks in log order under a frontier invariant.
A failed join re-raises its panic through `propagate_panic`; the function then applies `lemma_serial_values`.
Its returning output certifies completion of every registered task.
It also returns the task results in join order, and they and the stored values equal sequential execution of the tasks' specifications.
`completed_run` in `tests/verus/completion.rs` uses the `Runtime::finish` contract for arbitrary finite input.
A negative caller finishes after a detached spawn, which leaves a task without a handle; a mutation skips a join.
Verus checks this returning-result composition; eventual return remains the written argument below.

Consider a verified coordinator that registers tasks, closes the controller, and joins each task after its producers, as `Runtime::finish` does.
Assume A1–A6 below, including `no_pool_job_panics()`.
Then every registered task completes, and every call that the coordinator makes returns.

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
`lemma_producer` shows that each input's producer, the last earlier task that accesses its object, precedes its consumer.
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

One step remains a written argument: a joined task finishes once its inputs are published and signaled.
This is the second part of frontier progress; the internal `join_with_state` requires the receipts, so the step applies to every joined task.
The worker awaits only the predecessor cells from its registration; Verus does not track which cells a future awaits.
Its future suspends only at its input waits; its other steps are the body, storage operations, and verified code with checked termination.
Each wait returns by A2, whose ordering makes the swap see the set bit, so `lost_wakeup` does not run.
The body returns by A4 and storage by A3; A6 covers surrounding allocation, publication, and destruction.
A1 starts the future and delivers its result.

This claim excludes two cases.
A task that panics before publishing can leave later tasks on its objects and their joins waiting forever.
Detached tasks return no completion evidence, so their receipts never reach `VdcState`, and a run with a detached task cannot call `finish`.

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
