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

This is an assumption about task behavior; Verus checks invocation of the task body but does not prove this equation for arbitrary closures.
It does not assert that concurrent execution supplies the reference input values.
The argument below derives that correspondence from predecessor ordering under the separate no-bypass and faithful-storage assumptions.
Faithful storage applies equal write vectors in the same order and preserves objects outside those writes.

## Conditional value determinism

`VdcState::finish` proves that final versions and completed-task IDs match
`sequential_execution` for the controller's registration log. Store values are
outside that checked theorem. Under the assumptions above, the following
induction in log order establishes final-value equality outside Verus.

For each task and each declared object, its permit comes from the last earlier
accessor, after that accessor applies its effects, or protects the initial value
if there is no earlier accessor. By induction, this is the sequential reference
value; intervening tasks do not access the object. The task holds all its permits
through its body and application. Earlier-acquired objects remain stable while
it waits for the rest, and the footprint/no-bypass assumptions exclude other
accesses. Its reads therefore match the reference execution. Deterministic bodies
produce equal results and write vectors; faithful, ordered application produces
equal values, including last-write-wins for duplicate keys. Read-only accesses
preserve values while advancing versions.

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
The optimistic coordinator uses the input index as the task ID and applies writes through verified versioned storage instead.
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
The runtime joins all initial speculation before committing and finishes each retry before its commit.
After each join, the coordinator recovers exclusive storage ownership through `Arc::try_unwrap`; failure returns an error.
Validation requires every recorded version to equal the current storage version.
A mismatch discards the invocation before any of its writes are applied; the retry reads the committed prefix, so it needs no second validation.
Only writes advance versions, so read-only transactions never cause a retry.
Commit writes each object's first value and advances its version in one storage call; later writes to that object update only its value.
A successful `EpochOutput` exposes task completion, final storage values, and final-version equality with its committed transaction log.
It also states that each committed read observed the value left by the preceding commits.
These guarantees include empty-access tasks.

Equality with serial execution additionally assumes `read_deterministic` for each callback, stable values, and the same no-bypass restriction as above.
`read_deterministic` states the assumption in Verus: two invocations from fresh views return equal results and ordered writes when the second view agrees with the first on every object the first read.
It follows from deterministic control flow, because equal responses to corresponding reads produce the same next read, result, and writes.
This includes branch-dependent reads, absent objects, and duplicate write keys.
A callback discharges the assumption through its Verus postcondition, as `serial_results` in `tests/verus/optimistic_contract.rs` shows.
Results and values are compared with spec equality, so their types need structural equality; `Vec` and `String` results cannot discharge it.
`EpochOutput::results` and `into_store` expose the values the theorem describes.

Under that assumption, `run_epoch` proves `serializes`: every serial run returns the committed results and leaves the final storage values.
A serial run invokes each task from a fresh view of the values its predecessors left (`serial_run`).
The proof inducts on committed transactions in input order.
Each committed execution read, for every recorded object, the value left by the preceding commits.
A serial invocation from those values therefore agrees with the committed execution on everything it read, so read determinism gives the same output.
Applying equal writes then extends both runs to equal values, including ordered duplicate writes.
Eventual completion and the existence of a serial run remain outside the theorem.

See the [refinement implementation plan](refinement-plan.md) for the GSM design, implementation stages, and acceptance criteria.
