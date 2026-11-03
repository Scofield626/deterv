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

`TaskStore::read` rejects undeclared reads. The worker validates returned write
keys before entering `commit_effects`; that boundary independently
requires every written key to have a permit. Invalid accesses panic before the
offending read or write. This is a safety guarantee, not recovery or liveness:
successors of a failed task may remain blocked.

Invocation of the task body is verified and requires the closure's precondition for any
borrowed task facade. This invocation condition does not prove determinism.
The final-value semantic argument requires all of the following assumptions about tasks and shared store state, beyond the checked version protocol:

- Runs use the same initial map, ordered task list, and immutable task inputs.
  All tasks in one run access the same shared store state; another run must not mutate it.
- Each task is a deterministic function of its immutable inputs and the values
  of objects in its declared access set. Missing objects are represented by
  `None`; defaults must be deterministic and identical in both executions.
- Bodies access shared store state only through their supplied facade and returned effects.
  Access through captured references or other store handles, external writers, nondeterministic I/O, clocks, and randomness are excluded.
  The application must keep direct access to shared store state private and audit captures; Rust closure types alone cannot establish this no-bypass assumption.
- `CommitStore::store_read` faithfully returns the current value from shared store state, and `CommitStore::store_apply` applies the supplied writes in vector order, leaving all other keys unchanged.
  Duplicate keys therefore have last-write-wins semantics.
  The local `StoreWitness` intentionally promises values only for keys appearing once; it is not a whole-store snapshot.
- Successful completion includes application and successor publication, including
  tasks with empty access sets. Panicked or incomplete runs have no final-value
  conclusion.

## Deterministic task assumption

For a fixed task and immutable inputs, equal declared input values produce equal results and ordered writes.
Write this as `E_t(I) = (result, writes)`, where `I` maps each declared object to its value or `None` when absent.
For any two successful invocations of task `t`, `I1 = I2` implies `E_t(I1) = E_t(I2)`.
Equality of `writes` means equality of the ordered vectors, including duplicate keys.
Defaults for absent objects are part of the fixed task behavior.

In the pessimistic runtime, `spawn_task` takes the task specification and requires `deterministic_body`.
The body's postcondition must equal the specification applied to `TaskStore::inputs()`, the values at the task's held versions.
Those inputs hold only the declared objects, so no other object can affect the result.
Verus checks this contract for verified bodies; the unchecked harness adapters assume it.
A successful join returns the specification's result on those inputs.
`TaskStore::read` returns the corresponding input through the trusted `read_held` contract.
For other closures, this remains an assumption about task behavior.
It does not assert that concurrent execution supplies the reference input values.
The argument below derives that correspondence from predecessor ordering under the separate no-bypass and faithful-storage assumptions.
Faithful storage applies equal write vectors in the same order and preserves objects outside those writes.

The shared [task value model](../framework/spec/task.rs) expresses this behavior as `TaskSemantics<Value, Result>`.
It maps input values to a result and an ordered write vector, independently of either runtime.
`reads_determine_output` requires the recorded reads to cover every input dependency, including branch-dependent reads.
`valid_executions` also requires each invocation to follow its specification and its observed values to agree with preceding writes on those reads.
Given these premises, `lemma_task_value_refinement` proves that the recorded outputs equal `sequential_outputs`, the value-level reference, for an arbitrary task sequence.
`sequential_outputs` is separate from the version-only `sequential_execution`; no lemma connects the two.
The theorem states equality of the output sequences, not of final maps; equal batch sequences give equal `values_after` maps, including duplicate-key writes.
The optimistic runtime defines its committed storage values with the same `values_after`.

The [framework-only example](../tests/verus/task_semantics.rs) verifies a copy computation and connects its output to the witness released by `commit_effects`.
It also applies the theorem to dependent tasks, absent sources, empty batches, duplicate writes, and branch-dependent reads.
A mutation check confirms that omitting the branch read fails the theorem's read-coverage premise.
The execution records are mathematical data, not evidence that a worker ran or storage applied a batch.
Each runtime must separately connect its callbacks, input observations, and application evidence to the shared theorem.
The optimistic runtime discharges these premises for callbacks that satisfy `deterministic_optimistic_task`, as [described below](#optimistic-epochs).
The pessimistic runtime now ties each task's result to the values at its input versions.
Nothing yet relates a version's value to the preceding task's writes, so input agreement remains a written argument.

## Conditional value determinism

`VdcState::finish` proves that final versions and completed-task IDs match
`sequential_execution` for the controller's registration log. Store values are
outside that checked theorem. Under the assumptions above, the following
argument, outside Verus, establishes the premises of `lemma_task_value_refinement`.

For each task and each declared object, its permit comes from the last earlier
accessor, after that accessor applies its effects, or protects the initial value
if there is no earlier accessor. This is the value left by earlier writes
applied in log order; intervening tasks do not access the object. The task holds
all its permits through its body and application. Earlier-acquired objects
remain stable while it waits for the rest, and the footprint/no-bypass
assumptions exclude other accesses. Its reads therefore agree with those earlier
writes, which is the input-agreement premise. Deterministic bodies supply the
contract and read-coverage premises. The theorem then gives reference results
and write vectors; faithful, ordered application gives reference values,
including last-write-wins for duplicate keys. Read-only accesses preserve values
while advancing versions.

After successful completion of every task, each object's last accessor leaves
its reference final value. Untouched objects retain their initial values by the
store's frame contract. Thus successful runs with the same initial map, task log,
and immutable inputs have equal final maps. Empty-footprint tasks leave the map
unchanged but still require successful completion.

Physical writes are not an atomic batch.
Compliant tasks cannot observe partial application because the worker holds all permits until after application.
This argument neither assumes a live store equal to a sequential prefix nor establishes general linearizability.
Equal final access counts alone are insufficient.
`StoreWitness` records the store identity, task ID, exact ordered writes, and the permits borrowed during application.
`CommittedEffects` binds that witness to the advanced permits; release requires a match with the caller's intended store, task, and writes.
The pessimistic worker checks this match before publishing successors, then consumes the witness to create an opaque `TaskCompletion`.
Empty-access tasks also require application evidence.
The pessimistic runtime shares one VDC across its tasks and allocates task IDs from that controller.
The optimistic validator uses the input index as the task ID and applies writes through verified versioned storage instead.
Mutation checks reject omitted, substituted, or late application and reject callers that rely only on the version contract.
The implementation of reads and writes to shared store state remains trusted.
The separate Tokio runtime has no machine-checked refinement to this verified runtime.

## Optimistic epochs

The optimistic runtime records dynamic reads through `ReadView::get` instead of requiring a declared access set.
Its callbacks must support repeated execution, both at epoch start and after earlier transactions commit.
Verus checks callback preconditions, preserves the complete callback output in execution evidence, and checks validation before commit.
Each read records its object and the version returned by storage, including repeated reads and absent objects.
Callbacks borrow the `ReadView` mutably, and `get` is the only way to read through it.
Verus proves that each `get` appends its read, and the execution evidence takes the reads from the view after the callback returns.
Each recorded version therefore matches the storage that the callback read, and no read is omitted.
Storage implements the trusted `VersionedCommitStore` extension of `CommitStore`, and `run_epoch` requires a `StoreHandle<S, Versioned>` with no recorded versions.
`new_versioned` clears versions, and `clear_versions` prepares storage returned by an earlier epoch while keeping its values.
`run_epoch` also takes an epoch-local committed store: a second store, with no recorded versions, that holds this epoch's commits.
A successful epoch leaves it without versions.
The validator joins speculations in input order and commits each one while later speculations still run.
Commits go to the epoch-local committed store, so speculation keeps reading the unchanged epoch-start store.
A retry runs on the validator, reads the epoch-local committed store before the store, and finishes before its commit.
After the last join, the validator recovers exclusive storage ownership through `Arc::try_unwrap` and merges the epoch-local committed store; failure returns an error.
Validation requires every recorded version to equal the epoch-local committed store's current version.
A mismatch discards the invocation before any of its writes are applied; the retry reads the committed prefix, so it needs no second validation.
Only writes advance versions, so read-only transactions never cause a retry.
Commit writes each object's first value and advances its version in one storage call; later writes to that object update only its value.
A successful `EpochOutput` exposes task completion, final storage values, and final-version equality with its committed transaction log.
It also states that each committed read observed the value left by the preceding commits.
These guarantees include empty-access tasks.

Equality with sequential execution additionally assumes stable values and the same no-bypass restriction as above.
Each callback states its behavior with a `TaskSemantics` specification through `deterministic_optimistic_task`.
From a fresh view, the callback's postcondition must return that specification's result and ordered writes for the view's values.
Its recorded read set must cover every input dependency, including branch-dependent reads and absent objects.
Verus checks this contract for verified callbacks; for unverified callbacks, it is the deterministic-task assumption.
Results and values are compared with spec equality, so their types need structural equality; `Vec` and `String` results cannot discharge it.

Under that contract, `EpochOutput::lemma_serial_results` proves that results and final storage values equal `sequential_outputs` for the callbacks' specifications.
`run_epoch` does not apply this theorem; its postcondition `completed` records the committed executions that the theorem requires.
A verified caller invokes `output.lemma_serial_results(tasks, initial, semantics)` after a successful epoch, as the pessimistic runtime's callers invoke `VdcState::finish`.
The proof applies `lemma_task_value_refinement` to the committed executions in input order.
Execution evidence and `deterministic_optimistic_task` supply the contract and read-coverage premises.
The validator invariant supplies input agreement, because each committed read observed the value left by the preceding commits.
Commits do not change the store before the epoch ends, so initial speculative reads observe epoch-start values under the no-bypass assumption.
When validation fails, a retry against the committed prefix replaces all speculative reads, writes, and results.
`EpochOutput::results` and `into_store` expose the values the theorem describes, so verified callers can chain epochs.
`serial_results` in `tests/verus/optimistic_contract.rs` discharges the contract for a verified callback that reads and overwrites one object.
It derives that the second task reads the first task's write and that storage holds the last write.
Eventual completion remains outside the theorem.

See the [refinement implementation plan](refinement-plan.md) for the GSM design, implementation stages, and acceptance criteria.
