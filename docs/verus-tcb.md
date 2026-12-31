# Verified Runtime TCB Inventory

This file is the repo-specific trust inventory for the current Verus proof
surface. It lists every `external_body`, `assume_specification`, and
`uninterp spec` in the framework and verified runtimes, along with the exact
predicate each trusted item contributes, why it is still trusted, and which
verified call paths depend on it.

Scope notes:

- This inventory covers [pessimistic execution](../verified/pes/),
  [optimistic execution](../verified/opt/), and their shared framework.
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

Trusted files are `framework/types.rs`, `framework/spec/{sequential,task,history,liveness,runtime}.rs`, `theorems.rs`, `verified/pool.rs`, both runtime `store.rs` files, and `shared/*.rs`.
The tool counts only code inside `verus!`, so the plain Rust in `shared/{commit_store,fxhash,worker_pool}.rs` and other `#[verifier::external]` items are missing from the count.
The script fails when a `#[verifier::external]` item sits outside a trusted file and does not include one.

Some trusted spec still lives in files that also hold verified code, so the count omits it.
An auditor reads these items as well:

- `framework/store.rs`: the `StoreWitness` accessors, the external `CommitStore` trait specifications, the store identity and value views, and `holds_writes`, which `apply` ensures.
- `verified/pes/spec.rs`: `state_after` and `tasks_of`, which the pessimistic `init_state`, `final_state`, and `tasks` name.
- `verified/pes/vdc/spec.rs`: `VdcState::wf`, `VdcState::view`, `VdcView`, `version_after`, and the accessors that `finish` names.
- `verified/pes/runtime.rs`: `is_open`, `state`, `store_view`, and `spawned_tasks`, and the contracts of `new`, `next_task_id`, `spawn`, `spawn_detached`, and `store`, which define the log and its tasks.
  The spawn contracts name `spawn_requires` and `registered_task` in `verified/pes/vdc/spec.rs`.
  `handles_match_log`, with the `TaskHandle` view `task_id`, gives handle `k` the task at log position `k`; `finish` joins the handles in that order, which ties job `k` of `jobs()` to its `k`-th join.
- `verified/pes/signal.rs`: the `Wakeup` instance view `id`.
- `verified/pes/liveness.rs`: the `DeterministicRuntime` implementation's `tasks`, `init_state`, `final_state`, `wf`, and `jobs`, and the extra postconditions of `Runtime::finish`.
  `jobs` names the `awaits` relation in `verified/pes/vdc/spec.rs`.
- `verified/opt/mod.rs`: the `EpochOutput` completion, history, and result views.
- `verified/opt/spec.rs`: the committed-execution predicates and history projection behind those views.
- `verified/opt/validator.rs`: the `run_epoch` contract.
- `verified/opt/runtime.rs`: the contracts of `new` and `submit`, and the `DeterministicRuntime` implementation's `tasks`, `init_state`, `final_state`, `wf`, and `jobs`, and the extra postconditions of `Runtime::finish`.
- `verified/opt/refinement.rs`: the statements of `EpochOutput::lemma_history_sequential` and `EpochOutput::lemma_serial_results`.
- `verified/opt/speculation/spec.rs`: `invoked_as` and the view definition.
- `verified/opt/speculation/mod.rs`: the `ReadView` state and read views that `invoked_as` names.
- `framework/proof/task.rs`: the statement of `lemma_task_value_refinement`.

A planned `spec_t/` directory will move these items into trusted files, so the count will include them.

The list omits the crate-internal controller and task contracts, such as `Vdc::with_capacity`, `Vdc::next_task_id`, `VdcState::close`, and `join_with_state`; the `Runtime` contracts above are verified against them.
It also omits `agrees` in `verified/pes/spec.rs`, `VdcState::registered_outputs`, and the other `TaskHandle` views: `wf` names them, but `new` establishes `wf` and every operation preserves it, so a caller needs no fact they state.
The list also omits `committed` in `verified/pes/task/spec.rs`: `finish` proves its value postconditions from it, so it need not be trusted.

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
  `apply` also ensures `holds_writes` over its borrowed permits: at each permit's next version, its object holds its last write, or its value at the permit's version if `writes` skips it.
  This is the faithful-storage assumption, stated with `value_at`, so a later task's held read returns this value.
  Two applications at one permit version would contradict it, so `apply` is `pub(super)`, visible only in `framework/`, where its one call is in `commit_effects`.
  That call consumes the permits and advances each one; permits are linear and versions only advance, so each next version receives one claim.
  `apply` requires `no_overflow`, so each next version exists.
  No runtime proof uses `store_map` any more; `tests/contracts/task_semantics.rs` and the [stale application](../tests/mutations/framework/stale_application.patch) mutation still name it.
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

`DeterministicRuntime<S, T>` is the one statement both runtimes prove, in the style of VNR's `NodeReplicatedT`.
`S` is the type of the store that tasks read and write, and `init_state()` and `final_state()` are its states.
Its `finish` requires `wf()` and returns `Ok` or a panic's message in `Err`.
An `Ok` result holds the results of `sequential_outputs(init_state(), task_semantics(tasks()))`, and `final_state()` is `values_after` of those outputs.
`finish` returns `Ok` when `all_ok(tasks())` holds: no pool job panics (`pool_ok`) and no task panics (`task_ok`, in `framework/spec/task.rs`).
Both predicates are `uninterp spec`; Verus never proves them.
The trait also requires `lemma_live`, the [liveness theorem](#liveness) over `jobs()`.
Each implementation defines the five views, so an auditor reads those definitions with the trait:

| Runtime | `tasks` | `init_state` | `final_state` | `wf` | `jobs` |
|---|---|---|---|---|---|
| `verified::pes::Runtime<S, T>` | the tasks of the handles, in log order | `state_after(.., 0)`: each object's value at `INITIAL_VERSION` | `state_after(.., log.len())`: each object's value at its final version | `is_open()` and `handles_match_log()`: one handle per logged task | one worker per log position; `p` awaits `q` when `awaits(log, p, q)` |
| `verified::opt::Runtime<'a, S, T>` | the in-flight epoch's tasks | the store's values | the store's values | the epoch-local committed store is empty | one speculation per in-flight task; none awaits another |

`theorems.rs` holds two empty proof functions; each holds only if the named type implements the trait for all its parameters, and Verus checks that implementation's `finish` and `lemma_live` against the trait.
`deterministic` is the `implements`-style marker they ensure.
On `Ok`, the pessimistic `finish` also ensures completion of every logged task.
The optimistic one keeps `wf`, empties `tasks`, and leaves `init_state()` equal to `final_state()`, so the next epoch starts from `final_state`.
The optimistic `submit` seals a full epoch as `finish` does and returns its results with the same postcondition.

### `verified/pool.rs` and `shared/worker_pool.rs`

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

- `pool_ok` (`uninterp spec`, declared in `framework/spec/runtime.rs`)
  Trusted predicate: no job submitted to any pool in the program panics, including its factory, its future, and the pool code that runs them.
  Jobs include verified code, such as `speculate`; Verus does not rule out a panic there, and such a panic falsifies the predicate.
  Verus never proves it; success clauses use it as a hypothesis.
  Absence of panic does not establish termination.
  Downstream callers: `PoolHandle::join`, `TaskHandle` join methods, `run_epoch`, and the trait's `all_ok`.

- `TrustedPool::submit` (`assume_specification`)
  Trusted predicate: requires the factory precondition and binds successful handle results to a future satisfying the factory postcondition.
  Each successful result must also satisfy that future's predicate.
  Justification: channel delivery, factory execution, future polling, and panic transport remain trusted.
  Downstream callers: `spawn_task_impl` and `submit_epoch`.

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
  If `pool_ok()` holds and the join returns, the result is `Ok`.
  Justification: consuming the result receiver returns a future's output at most once.
  Workers drive each `LocalSet` until its tasks complete and never abort a job, so an error means that the job's factory or future panicked.
  Dropping a handle detaches its task rather than aborting it.
  Downstream callers: verified `TaskHandle` join methods and the optimistic validator.

Explicit pool shutdown drains the queue and local tasks before joining worker threads.
It can wait indefinitely after a predecessor fails or abandons its permits.
Pool destruction without explicit shutdown does not promise completion.
The final theorem requires successful completion evidence; neither cancellation nor a failed join supplies it.
These are safety contracts for completed runs, not verified scheduling or recovery guarantees.

### `verified/pes/signal.rs`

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

### `verified/pes/authority_cell.rs`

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

### `verified/pes/vdc/`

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
`Vdc::cells_match` connects the concrete map to registered versions, setup authorities, and each pending cell's recorded identity.
Construction establishes this invariant; registration preserves it.

### `verified/pes/refinement.rs`

`lemma_serial_values` reads each task's input versions from access counts over the controller's private registration history.

Successful joins record completion tokens in `VdcState`, including for tasks with no access slots.
`VdcState` also records each created cell's instance id and the receipts that joined tasks return.
A completion enters `VdcState` only through `record_completion`, which requires receipts for the task's input slots above the initial version.
Registration hands out the recorded cell of each such slot, so these receipts belong to the same cells.
`join_with_state` passes this requirement on, so producers join first.
`lemma_inputs_published` shows that these receipts exist once the tasks that the task awaits have completed.

Both spawn variants record tasks in the controller's registration history.
Detached submission returns no handle or completion token to the caller, so it cannot by itself supply the completion evidence required by `finish`.
Callers supply input versions matching the controller's registered versions when spawning.

### `verified/pes/runtime.rs`

`Runtime<S, T>` owns the pool, the store, the controller, its `VdcState`, the setup `Authorities`, and one handle per spawned task, which holds the task.
No caller passes a controller, its state, authorities, or handles.
`is_open()` is `state().wf()`, an open controller, and `agrees()`: `Vdc::cells_match`, `Vdc::allocations_wf`, and agreement between each recorded authority ID and its object's handle.
`wf()` adds `handles_match_log()`: one handle per logged task, carrying the run's store and authorities and the task's registered successor cells.
`new` establishes `wf()`; `spawn` and `next_task_id` preserve it, and `spawn` appends its task to `tasks()` without changing `init_state()`.
`spawn_detached` keeps only `is_open()`: its task has no handle, so `finish` is unavailable afterwards.
`TrustedPool::new` and `shutdown` are outside Verus, so callers construct the pool and shut it down in the closure passed to `into_pool`.

### `verified/pes/task/`

The worker invokes the task on its `TaskStore`, whose `state()` holds the store's values at the held versions.
The postcondition of `run` gives the task's result; for unverified tasks it is the deterministic-task assumption.

The worker constructs `TaskCompletion` after applying writes to shared store state and publishing successor permits.
The private completion module, `task/completion.rs`, makes `publish_successor_cells` the sole constructor.
It consumes matching application evidence and returns completion containing the task ID.
The completion also holds one receipt per successor cell, keyed by slot, so a task cannot complete without publishing every successor.

(`collect_authority_handles` is now verified — it is a recursive proof
function that clones task-local `Arc<ObjInvariant>` handles into positional
order. The prior `external_body` + `panic!` body is gone. No trust entry.)

### `verified/pes/store.rs`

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

`tests/verified/harness.rs` supplies shared setup.
Runtime tests live in `tests/verified/`; benchmarks live in `benches/`.

Most smoke/benchmark setup and scheduling helpers are `external_body` drivers.
Their dynamic `TaskSpec` validation checks shape; it is not a proof of every
spawn precondition. They are measurement scaffolding outside checked caller
reasoning. The exception is `run_refinement_chain` and its `run_refinement_e2e`
entry: runtime construction, allocation, spawning, `Runtime::finish`, and loop invariants are verified. Only
`e2e_pool_store` construction is trusted and it has no ghost postconditions.

The refinement loop is a verified integration test: it spawns tasks accessing both `x` and `y`, then calls `Runtime::finish`.
It also includes a task with no accesses, whose completion must still be recorded; the harness separately exercises a run with no tasks.
The resulting agreement covers registered versions, completed task IDs, and serial results and stored values; the value part rests on the [task contract and storage assumptions](task-semantics.md).

Unverified closures become tasks through `Unchecked<F>` in `tests/verified/harness.rs`, the harness's one task adapter.
Its `semantics` is `uninterp spec`, and its `run` is `external_body`.
Trusted predicate: the closure returns its unspecified semantics on the view's state, and its reads determine those semantics.
This is the deterministic-task assumption; before, the `external_body` harness passed `Ghost::assume_new()` semantics and skipped `deterministic_body`.
The closure reads through `Reader`, an `external_body` struct around the view's `get` with no contract.
Both smoke suites and the benchmark drivers use this adapter.
Verified code must not construct `Unchecked`: it would gain `Task::run`'s postcondition without proof.

### `verified/opt/validator.rs`, `mod.rs`, `speculation/`, and `workers.rs`

`run_epoch` is a blocking, single-epoch example that reuses `TrustedPool`.
It uses `StoreHandle<S, Optimistic>`, not `StoreWitness` or `commit_effects`.
Storage implements `OptimisticCommitStore`; the `StoreHandle<S, Optimistic>` entry above lists the trusted storage operations.
`InMemoryOptimisticStore<V>` (`external_body` struct, with plain Rust trait impls) is the trusted sharded `HashMap` implementation in `verified/opt/store.rs`.
Shared reads lock one shard; operations through `&mut self` use the shards without locking.
Each entry holds one object's value.
Every instance uses the same shard function, so a merge drains each epoch-local committed shard into the matching store shard.
Values are `Copy`, so reads and writes return exactly the stored value; other stores must preserve values themselves.
`merge_exclusive` in `verified/opt/workers.rs` is a trusted adapter for `Arc::get_mut`, which the pinned vstd does not specify.
It merges the epoch-local committed store into the shared store, and it panics if another owner remains.
Each job drops its `Arc` clone before its join returns, and the validator keeps no other clone, so no other owner remains after the joins.
Verus does not check that the validator holds the last `Arc`; this is a written argument.
The adapter's postcondition describes the value after a normal return; it proves neither exclusive ownership nor absence of this panic.
For example, an extra validator `Arc` clone would still verify but make reclamation panic.
`Task::run` has no precondition.
`invoke_task` in `verified/opt/speculation/mod.rs` is a trusted adapter that invokes a task once under `catch_unwind`.
When `run` returns, `invoke_task` returns its output with the postcondition that Verus derives for a direct call, `call_ensures(T::run::<ReadView<S>>, ..)`.
After a panic, including a panic in a storage read through the view, it returns `None`.
`task_ok(task)` (`uninterp spec`) states that no execution of `task` panics; a returning `invoke_task` then returns `Some`.
Task termination is a separate assumption.
Such a call also runs the verified `ReadView::get`; Verus does not rule out a panic there, and such a panic falsifies the predicate.
Verus never proves `task_ok`; success clauses use it as a hypothesis.
The optimistic `Runtime::finish` returns a failed epoch's `Err`, and its `all_ok` clause follows from `run_epoch`'s.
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

Verus proves that, when no pool job panics and no input task panics, `run_epoch` can return only `Ok`: a stale read is retried, never failed.

The runtime completion theorem, the optimistic `Runtime::finish` in `verified/opt/runtime.rs`, composes completion with serial results for generic storage, results, and tasks.
`submit` queues each task in the in-flight epoch; once it holds `epoch_size` tasks, `submit` seals it and returns its results, and `finish` seals a partial one.
Sealing runs `run_epoch` on the runtime's shared store, returns a failed epoch's `Err`, and applies `EpochOutput::lemma_serial_results`, which uses each task's contract.
Its contract exposes exact serial results and storage values for the in-flight epoch, and the next epoch starts from the final state.
`sealed_epochs` in `tests/contracts/opt_contract.rs` seals two epochs through one `Runtime`; the second reads the first one's write.
The [liveness theorem](#liveness) rests on the assumptions below.

| ID | Assumption | Boundary |
|---|---|---|
| B1 | Fair execution gives each runnable speculation job and the validator execution steps, and delivers each completed result to its join. No other job on the pool blocks its worker thread indefinitely. For `Ok`: no pool job anywhere in the program panics (`pool_ok`). | `TrustedPool`, Tokio `LocalSet`, `PoolHandle::join`; verified job code (`submit_epoch`'s closure, `speculate_shared`, `speculate`); other jobs that share the pool |
| B2 | Each task execution returns or panics, without waiting for another task. Dropping a task, its output, or a panic payload returns. | Application tasks; destructors of the task result type `R` and the store value type `S::Value`; panic payloads of tasks and storage reads |
| B3 | Each storage operation, including the drop of the store after an error, returns or panics. | `OptimisticCommitStore` implementation |
| B4 | For `Ok`: no input task panics (`task_ok`), including in its storage reads. | Application tasks and storage reads; verified `ReadView::get` |
| B5 | The validator never runs on a pool worker. `PoolHandle::join` blocks the calling thread, so a validator on the only worker of `pool` would wait for speculation jobs that never run. | Caller of `run_epoch` |
| B6 | For `Ok`: submission, allocation, trusted storage operations, and destructors outside `invoke_task` finish normally. Reclamation has only the validator's remaining `Arc`, as argued above. | `TrustedPool::submit` and `WorkerPool::execute`; trusted storage operations; `merge_exclusive`; allocation and destruction |

As a runtime check, the smoke test in `tests/verified/opt.rs` runs this code, including a stale retry, and unwraps each epoch result.

## Pessimistic liveness assumptions

`Runtime::finish` in `verified/pes/liveness.rs` provides the runtime completion theorem for a finite registered run.
It requires only `wf()`: the runtime holds one handle per logged task.
It closes registration and joins tasks in log order.
A failed join returns its `Err`; after the last join, the function applies `lemma_serial_values`.
Its `Ok` output certifies completion of every registered task.
It also returns the task results in join order, and they and the stored values equal sequential execution of the tasks' specifications.
`completed_run` in `tests/contracts/completion.rs` uses the `Runtime::finish` contract for arbitrary finite input.
A negative caller finishes after a detached spawn, which leaves a task without a handle; a mutation skips a join.
The [liveness theorem](#liveness) rests on the assumptions below.

| ID | Assumption | Boundary |
|---|---|---|
| A1 | The pool runs every submitted job, polls every woken future on its worker, and delivers each result to its join. No pool job panics (`pool_ok`) | `TrustedPool`, `PoolHandle::join`, Tokio `LocalSet` |
| A2 | A `Wakeup::wait` completes only after `signal` on the same wakeup, which makes the publication visible to the waiter. After that signal, the wait completes and its executor polls it again | `Wakeup`, Tokio `Notify`, the worker executor |
| A3 | Storage operations return | User-provided `CommitStore` |
| A4 | Task bodies return without blocking on other tasks | Application code |
| A5 | The coordinator never runs on a pool worker | Coordinator code, whose `join` calls block their thread |
| A6 | Submission, allocation, notification, and destruction finish normally | Pool submission, allocations, wakeups, and destructors of storage, tasks and their captured values, task results, and store values |

Verus checks the following facts behind R in the [liveness](#liveness) table.
Each task completion carries one receipt per successor cell, and each receipt comes from the cell's atomic publication and a signal of its wakeup.
Each cell's TSM instance has one `wakeup_cap`, which `Wakeup::new` consumes, so the taker awaits the wakeup that publication signals.
Each cell is awaited at most once, and registration gives each task the recorded cell of every input slot above the initial version.
Every registered task is submitted, whether joinable or detached.

A task that panics before publishing can leave later tasks on its objects and their joins waiting forever; P excludes it.
Detached tasks return no completion evidence, so a run with a detached task cannot call `finish`.
`Cargo.toml` pins Tokio 1.50.0 because A1 and A2 rely on its cross-thread `LocalSet` wakeup.
The `cross_worker_wakes` smoke case exercises that wakeup.

## Liveness

The [commit-point proofs](liveness.md) assume progress of each enabled worker or validator segment and delivery of its notifications or joined output.
Mapping actual schedules to those predicates remains an assumption. The executable optimistic bound counts attempts through `speculate` and relies on one task invocation per call to the existing trusted `invoke_task` adapter.
The following join theorem has its own environment assumptions.

`DeterministicRuntime::lemma_live` requires `wf()` and ensures `jobs().count == tasks().len()` and `eventually_complete(jobs())`, which the trusted `framework/spec/liveness.rs` defines:

- `Jobs { count, awaits }`: jobs `0..count` in the order that `finish` joins them; job `p` awaits job `q` only if `awaits(p, q)`.
- A run maps each step to a `Progress { done, prefix }`: `done` is the set of jobs the pool has run to the end, in any order; `prefix` is how many jobs `finish` has joined, which are jobs `0..prefix` because it joins in job order.
- `env(jobs, run)` is three assumptions.
  `monotone`: `done` and `prefix` only grow.
  `pool_fair`: a job whose awaited jobs are all done (`ready`) is done at some step.
  `join_returns`: once the next job that `finish` joins is done, `prefix` grows at some step.
- `eventually_complete(jobs)`: every run in `env` reaches a step where `prefix >= count`.

Both runtimes prove `lemma_live` with `lemma_eventually_complete` in `framework/proof/liveness.rs`, which requires `acyclic(jobs)`: each job awaits only earlier jobs.
Between joins and after the last join, `finish` runs verified code, whose loops terminate, and trusted calls, which T assumes return, so it returns once it has joined every job.
No assumption bounds step counts, so neither does the theorem.

| ID | Assumption | Source | Checked by Verus |
|---|---|---|---|
| R | `monotone` for `done` and `pool_fair`: done jobs stay done, and a ready job is done at some step | A1–A4, A6; B1–B3, B6 | PES: a job whose awaited jobs have completed holds a receipt for each cell it takes, and a worker returns only after it publishes and signals every successor cell |
| J | `monotone` for `prefix` and `join_returns`: `prefix` only grows, and grows once the job being joined is done | A1, A5; B1, B5 | none; the `for` loops of `finish` and `run_epoch` join the handles in vector order, and `handles_match_log` and `submit_epoch` put job `k`'s handle at position `k` |
| D | job `p` awaits job `q` only if `jobs().awaits(p, q)` | PES: a worker awaits only its predecessor cells. OPT: a speculation has no `.await` | PES: `finish` derives each join's receipts through `jobs().awaits`, so it names every producer. The trait fixes only `jobs().count`, so the definitions of `jobs()` and `awaits` must be read |
| P | `pool_ok()` | A1, B1 | hypothesis of `finish`'s `Ok` clause |
| N | `task_ok(task)` for every task | B4 | hypothesis of `finish`'s `Ok` clause |
| T | trusted calls return: `Vec` and `Arc` operations, `invoke_task`, storage operations, and `merge_exclusive` | A3, A6; B2, B3, B6 | none; Verus reads trusted contracts as total |
| Termination | every exec loop has `decreases` | the tool | `verus-check.sh` rejects `exec_allows_no_decreases_clause` and `assume_termination` |

R and J restate the A and B rows per job; an auditor checks what the last column leaves out.
No ghost state records the run; R and J assume that the real execution is one.
Verus does not rule out a panic in verified code, such as a failed allocation or the `Vec::push` in `ReadView::get`.
Such a panic in a pool job or a task falsifies P or N; in `finish` or the validator, it unwinds out of `finish`, which A6 and B6 exclude.

The pessimistic `finish` joins in log order by frontier induction.
`frontier(log, done)` is the earliest log position whose task is not in `done`.
`lemma_frontier_monotone` shows that a growing done set never moves the frontier back, and that completing the frontier task moves it forward.
Workers complete tasks out of order, so one completion can move the frontier past several positions.
For example, if T1, T2, T3, and T5 have completed, the frontier is T4, and completing T4 moves it to T6; `frontier_skips_done_tasks` in `tests/contracts/completion.rs` checks this.
The loop invariant keeps the join index `k` at or below the frontier of `state().completed()`, and `handles_match_log` puts the handle of log position `k` at position `k`.
`lemma_acyclic` proves `acyclic(jobs())`: a task awaits only the last earlier task to access each of its objects.
So every job that job `k` awaits is behind the frontier and has completed, and `lemma_inputs_published` supplies the receipts that its join requires.

The optimistic `run_epoch` joins in input order by prefix induction.
`submit_epoch` puts task `k`'s speculation at position `k`, and no speculation awaits another job, so `acyclic(jobs())` holds.
The loop invariant keeps the committed prefix at the join count while no failure occurs: the `k`-th join commits task `k`.
`commit_next` validates the joined speculation, retries it once on the validator if a read is stale, and commits it, extending the sequential history through `lemma_append`.
`accept_speculation` has no loop, so each task runs at most twice.

Verus rejects these mutations:

- [`pes/wait_free_jobs`](../tests/mutations/pes/wait_free_jobs.patch), [`pes/wait_free_worker`](../tests/mutations/pes/wait_free_worker.patch): `jobs()` or `awaits` omits a producer.
- [`pes/vacuous_jobs`](../tests/mutations/pes/vacuous_jobs.patch): `jobs()` has no jobs.
- [`pes/err_finish`](../tests/mutations/pes/err_finish.patch), [`opt/err_finish`](../tests/mutations/opt/err_finish.patch): `finish` always returns `Err`.
- [`opt/skipped_retry`](../tests/mutations/opt/skipped_retry.patch): the validator fails a stale task.
- [`opt/missing_completion`](../tests/mutations/opt/missing_completion.patch): a step does not extend the committed prefix.

`tests/contracts/completion.rs` checks that the theorem is not vacuous.
`env_run` builds a run in `env` for any jobs, `self_wait` shows that a job awaiting itself violates `eventually_complete`, and `worker_awaits_producer` shows that a worker awaits its producer.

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
