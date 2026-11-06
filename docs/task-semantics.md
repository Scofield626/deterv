# Access and task contract

In the pessimistic runtime, each task declares one **access set**.
Dependency tracking treats every object in that set identically, regardless of whether the task reads or writes it.
As in the unverified runtime, a task accesses an object at version `v` and
releases its successor at version `v + 1`. There is no separate epoch counter
or read/write dependency mode.

The worker acquires permits for the entire access set before invoking the body,
applies its returned updates, advances each object's version, and publishes
successor permits. The returned write vector specifies the store updates; it
does not define another dependency set. Every updated key must belong to the
access set, but the task need not update every accessed object.

`TaskStore::get` rejects undeclared reads. The worker validates returned write
keys before entering `commit_effects`; that boundary independently
requires every written key to have a permit. Invalid accesses panic before the
offending read or write. This is a safety guarantee, not recovery or liveness:
successors of a failed task may remain blocked.

Both runtimes take tasks that implement the `Task` trait in the [task value model](../framework/spec/task.rs).
A task pairs `spec fn semantics` with an exec `run` over any `TaskView`, the trait that both runtimes' views implement.
Both runtimes' value theorems rest on the following assumptions about tasks and shared store state, beyond the checked version protocol:

- Runs use the same initial map, ordered task list, and immutable task inputs.
  All tasks in one run access the same shared store state; another run must not mutate it.
- Each task is a deterministic function of its immutable inputs and the values
  of objects in its declared access set. Missing objects are represented by
  `None`; defaults must be deterministic and identical in both executions.
- Tasks access shared store state only through their supplied view and returned effects.
  Access through captured references or other store handles, external writers, nondeterministic I/O, clocks, and randomness are excluded.
  The application must keep direct access to shared store state private and audit captures; Rust types alone cannot establish this no-bypass assumption.
- `CommitStore::store_read` faithfully returns the current value from shared store state, and `CommitStore::store_apply` applies the supplied writes in vector order, leaving all other keys unchanged.
  Duplicate keys therefore have last-write-wins semantics.
  The local `StoreWitness` intentionally promises values only for keys appearing once; it is not a whole-store snapshot.
  `StoreHandle::apply` states this assumption for the pessimistic runtime as `holds_writes`: at each held permit's next version, the object holds its last write, or its value at the held version if unwritten.
- Successful completion includes application and successor publication, including
  tasks with empty access sets. Panicked or incomplete runs have no final-value
  conclusion.

## Deterministic task assumption

For a fixed task and immutable inputs, equal declared input values produce equal results and ordered writes.
Write this as `E_t(I) = (result, writes)`, where `I` maps each declared object to its value or `None` when absent.
For any two successful executions of task `t`, `I1 = I2` implies `E_t(I1) = E_t(I2)`.
Equality of `writes` means equality of the ordered vectors, including duplicate keys.
Defaults for absent objects are part of the fixed task behavior.

`Task::run` states this assumption as its postcondition.
`semantics(state)` is the task's result and ordered writes when it is invoked on store state `state`; the serial reference applies it to the store that the preceding tasks left.
`run` returns the semantics of its view's `state()`, and every state that agrees with that one on the objects read has the same semantics.
The view records those objects: each `get` adds its object to `reads()`.
A runtime therefore need not supply the serial state, only a state that agrees with it on the recorded reads.
In the pessimistic runtime, the view is a `TaskStore`, whose `state()` holds the declared objects at the task's held versions.
Its `get` panics on any other object, so the reads lie within the access set.
In the optimistic runtime, the view is a `ReadView`, whose `state()` is the whole epoch-start store; the validator checks the recorded reads, so no declared read set is needed.
Verus checks this contract for verified tasks; the harness's `Unchecked` adapter assumes it for unverified closures.
A successful join returns the specification's result on those inputs.
`TaskStore::get` returns the corresponding input through the trusted `read_held` contract.
The contract does not assert that concurrent execution supplies the reference input values.
The [pessimistic value refinement](#pessimistic-value-refinement) derives that correspondence from predecessor ordering under the separate no-bypass and faithful-storage assumptions.
Faithful storage applies equal write vectors in the same order and preserves objects outside those writes.

The shared task value model expresses this behavior as `TaskSemantics<Value, Result>`.
It maps a store state to a result and an ordered write vector, independently of either runtime.
`reads_determine_output` requires the recorded reads to cover every input dependency, including branch-dependent reads.
`valid_executions` also requires each execution to follow its specification and its observed values to agree with preceding writes on those reads.
Given these premises, `lemma_task_value_refinement` proves that the recorded outputs equal `sequential_outputs`, the value-level reference, for an arbitrary task sequence.
`sequential_outputs` is separate from the version-only `sequential_execution`; no lemma connects the two.
The theorem states equality of the output sequences, not of final maps; equal batch sequences give equal `values_after` maps, including duplicate-key writes.
The optimistic runtime defines its committed storage values with the same `values_after`.

The [framework-only example](../tests/verus/task_semantics.rs) verifies a copy computation and connects its output to the witness released by `commit_effects`.
It also applies the theorem to dependent tasks, absent sources, empty batches, duplicate writes, and branch-dependent reads.
A mutation check confirms that omitting the branch read fails the theorem's read-coverage premise.
The execution records are mathematical data, not evidence that a worker invoked a task or storage applied a batch.
Each runtime must separately connect its task executions, input observations, and application evidence to the shared theorem.
The optimistic runtime discharges these premises from each task's `Task::run` contract, as [described below](#optimistic-epochs).
The pessimistic runtime discharges them from each worker's proof, as [described below](#pessimistic-value-refinement).

## Pessimistic value refinement

`VdcState::finish` proves that final versions and completed-task IDs match
`sequential_execution` for the controller's registration log.
`lemma_serial_values` in `verified_rt/refinement.rs` proves the value statement: joined tasks, in log order, produce `sequential_outputs` of their specifications, and the store holds the values those outputs leave.
Each object's values are indexed by version: `state_after(.., p)` is each object's value at its version after the first `p` logged tasks.
Version `INITIAL_VERSION` holds the initial value, and the task at position `p` reads each declared object at its version after the first `p` tasks.

Each worker proves `committed` before it completes, and a successful join delivers that proof:

- The task's output depends only on its declared objects.
  `Task::run` makes its reads determine its output, and `TaskStore::get` rejects undeclared reads.
  `run` borrows the view mutably, so the worker checks the view's declared objects again after `run`; the check cannot fail.
- At each declared object's next version, the store holds the task's writes applied to its inputs.
  `holds_writes` gives this for each held permit; read-only accesses keep the value while advancing the version.

The proof is an induction over log prefixes.
After the first `p` tasks, the values at their versions are `values_after` of their outputs, because the task at `p` changes exactly its declared objects, each to its committed value.
Its inputs therefore agree with the values the earlier outputs leave on its declared objects, which is the input-agreement premise of `lemma_task_value_refinement`.
The other premises follow from each worker's proof, and the theorem gives the sequential outputs.
Untouched objects keep their initial values at `INITIAL_VERSION`.
Empty-footprint tasks leave the store unchanged but still require a successful join.
The runtime creates and keeps every task's handle, so no handle comes from another run.

Physical writes are not an atomic batch.
Compliant tasks cannot observe partial application because the worker holds all permits until after application.
This proof neither assumes a live store equal to a sequential prefix nor establishes general linearizability.
Equal final access counts alone are insufficient.
`StoreWitness` records the store identity, task ID, exact ordered writes, and the permits borrowed during application.
`CommittedEffects` binds that witness to the advanced permits; release requires a match with the caller's intended store, task, and writes.
The pessimistic worker checks this match before publishing successors, then consumes the witness to create an opaque `TaskCompletion`.
That completion carries one publication receipt per successor cell.
Empty-access tasks also require application evidence.
The pessimistic runtime shares one VDC across its tasks and allocates task IDs from that controller.
The optimistic validator uses the input index as the task ID and applies writes through `StoreHandle<S, Optimistic>::write` instead.
Mutation checks reject omitted, substituted, or late application and reject callers that rely only on the version contract.
The implementation of reads and writes to shared store state remains trusted.
The separate Tokio runtime has no machine-checked refinement to this verified runtime.

`Runtime::finish` composes producer-first joins with `lemma_serial_values`; a failed join re-raises its panic.
Its returning result certifies all registered task IDs, and serial results and stored values.
It implements `DeterministicRuntime`, the top-level statement in `framework/spec/runtime.rs`, which `theorems.rs` names for both runtimes.
The [pessimistic liveness assumptions](verus-tcb.md#pessimistic-liveness-assumptions) supply the separate eventual-return argument.

## Optimistic epochs

The optimistic runtime records dynamic reads through `ReadView::get` instead of requiring a declared access set.
Its tasks must support repeated execution, both at epoch start and after earlier transactions commit; `run` takes `&self` and has no precondition.
Verus preserves the complete output of each `run` in execution evidence and checks validation before commit.
Each read records its object, including repeated reads and absent objects.
Tasks borrow the `ReadView` mutably, and `get` is the only way to read through it.
Verus proves that each `get` appends its read, and the execution evidence takes the reads from the view after `run` returns.
The recorded read set therefore includes every object that the task read through the view.
Storage implements the trusted `OptimisticCommitStore` extension of `CommitStore`, and `run_epoch` accepts a `StoreHandle<S, Optimistic>` with any values.
`run_epoch` also takes an epoch-local committed store: a second store that holds this epoch's commits.
`run_epoch` requires it to be empty, so it holds exactly the objects that this epoch's commits wrote.
On success, `run_epoch` leaves it empty, so the next epoch can reuse both stores without clearing them.
`new_optimistic` states nothing about the wrapped store's values, so a verified caller calls `clear` on a new epoch-local committed store.
After an error, the epoch-local committed store keeps the committed prefix, and `clear` prepares it for reuse.
The validator joins speculations in input order and commits each one while later speculations still run.
Commits go to the epoch-local committed store, so speculation keeps reading the unchanged epoch-start store.
A retry runs on the validator, reads the epoch-local committed store before the store, and finishes before its commit.
After the last join, the validator gets exclusive storage access through `Arc::get_mut` and merges the epoch-local committed store; `merge_exclusive` panics if another owner remains.
A read is stale exactly when an earlier commit in this epoch wrote its object, that is, when the epoch-local committed store holds that object.
Validation requires that no read is stale.
A stale read discards the execution before any of its writes are applied; the retry reads the committed prefix, so it needs no second validation.
Only writes enter the epoch-local committed store, so read-only transactions never cause a retry.
Commit applies each write to the epoch-local committed store in the task's write order, so the last write to an object wins.
On success, `run_epoch` ensures `completed` and leaves the store at the replay of the committed history.
It also states that each committed read observed the value left by the preceding commits.
These guarantees include empty-access tasks.

Equality with sequential execution additionally assumes stable values and the same no-bypass restriction as above.
Each task states its behavior with its `semantics`, and `Task::run`'s postcondition returns that specification's result and ordered writes for the view's state.
Its recorded read set must cover every input dependency, including branch-dependent reads and absent objects.
Verus checks this contract for verified tasks; for unverified tasks, it is the deterministic-task assumption.
Results and values are compared with spec equality, so their types need structural equality; `Vec` and `String` results cannot discharge it.

Under that contract, `EpochOutput::lemma_serial_results` proves that the results and the replayed history's values equal those of `sequential_outputs` for `task_semantics(tasks)`, the tasks' specifications.
`run_epoch` does not apply this theorem; its postcondition `completed` records the committed executions that the theorem requires.
A verified caller invokes `output.lemma_serial_results(tasks, initial)` after a successful epoch, as the pessimistic runtime's callers invoke `VdcState::finish`.
Alternatively, `Runtime::finish`, the optimistic `DeterministicRuntime` implementation, composes the success and serial-result contracts in the runtime API.
Its `submit` queues tasks in the in-flight epoch; once the epoch reaches its size, `submit` seals it and returns its results, and `finish` seals a partial one.
Sealing runs `run_epoch` on the shared store, re-raises a failed epoch's panic, and applies `lemma_serial_results` to its successful output.
The store changes only when an epoch seals, so the in-flight epoch starts from the store's values and leaves the serial values there.
The proof applies `lemma_task_value_refinement` to the committed executions in input order.
Execution evidence and the `Task::run` postcondition supply the contract and read-coverage premises.
The committed history is `sequential` for any tasks (`EpochOutput::lemma_history_sequential`), so each committed read observed the value left by the preceding commits; this supplies input agreement.
Commits do not change the store before the epoch ends, so initial speculative reads observe epoch-start values under the no-bypass assumption.
When validation fails, a retry against the committed prefix replaces all speculative reads, writes, and results.
`EpochOutput::results` and the caller's store expose the values the theorem describes, so verified callers can chain epochs.
`serial_results` in `tests/verus/optimistic_contract.rs` invokes a verified task that reads and overwrites one object.
It derives that the second task reads the first task's write and that storage holds the last write.

Verus also proves that, when no pool job panics and no input task panics, `run_epoch` can return only `Ok`.
These claims require all `run_epoch` preconditions, including an initially empty epoch-local committed store.
The private `commit_next` contract proves that each successful step extends the committed prefix by exactly one and preserves its earlier executions and results.
With the documented fairness, termination, and normal-completion assumptions, these no-panic hypotheses imply eventual `Ok`.
Join completion follows from runnable-job execution and result delivery.
With the deterministic-task, no-bypass, and faithful-storage assumptions, it commits each task once in input order and returns serial results and storage values.
It makes at most two executions per task: one speculation and, only when stale, one retry against the stable committed prefix.
The finite eventuality argument and execution bound are written arguments; Verus checks the prefix steps and their composition with serial results on return.
The executable theorem `Runtime::finish` exposes that composition; it does not prove eventual return.
Merging into the store also relies on the written last-`Arc` ownership argument, which its trusted adapter does not verify.
The [optimistic liveness section](verus-tcb.md#optimistic-liveness) states the conditional theorem and separates these assumptions from the checked contracts.

See the [refinement implementation plan](refinement-plan.md) for the GSM design, implementation stages, and acceptance criteria.
