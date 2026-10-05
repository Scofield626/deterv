# Access and task contract

Each task declares one **access set**. Dependency tracking treats every object
in that set identically, regardless of whether the task reads or writes it.
As in the unverified runtime, a task accesses an object at version `v` and
releases its successor at version `v + 1`. There is no separate epoch counter
or read/write dependency mode.

The worker acquires permits for the entire access set before invoking the body,
applies its returned updates, advances each object's version, and publishes
successor permits. The returned write vector specifies the store updates; it
does not define another dependency set. Every updated key must belong to the
access set, but the task need not update every accessed object.

`TaskStore::read` rejects undeclared reads. The worker validates returned write
keys before entering `commit_effects_concurrent`; that boundary independently
requires every written key to have a permit. Invalid accesses panic before the
offending read or write. This is a safety guarantee, not recovery or liveness:
successors of a failed task may remain blocked.

Callback invocation is verified and requires the closure's precondition for any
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

## Conditional value determinism

`TrustedVdcState::finish` proves that final versions and completed-task IDs match
`sequential_execution` for the controller's registration log.
Store values remain outside that runtime theorem.
`framework::refinement::theorem_final_value_refinement` verifies the conditional value induction using the model in `framework/spec/values.rs`.
Connecting actual callback execution and storage reads to its premises remains a written argument under the assumptions above.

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
Compliant tasks cannot observe partial application because the worker holds all access permits until after application.
This argument neither assumes a live store equal to a sequential prefix nor establishes general linearizability.
Equal final access counts alone are insufficient.
`StoreWitness` supplies local evidence for the intended writes; mutation checks reject an omitted apply call or an empty batch substituted for those writes.
The implementation of reads and writes to shared store state remains trusted.
The separate Tokio runtime has no machine-checked refinement to this synchronous runtime.

See the [refinement implementation plan](refinement-plan.md) for the GSM design, implementation stages, and acceptance criteria.

## Conditional value theorem and remaining boundary

`TaskEvaluation` specifies an object's value after a task executes and applies its writes.
It receives the task ID, the complete declared input map, and the object ID.
Immutable task inputs are fixed by task ID within the evaluator.
Instantiating this function for a callback must include ordered write application, last-write-wins for duplicates, and preservation of unwritten objects.
`None` represents absence, so missing objects and deterministic defaults remain distinguishable.
The sequential reference model changes only the declared access set and preserves all other objects.

`TaskInputs` supplies each task's observed values by log position and object.
It is a mathematical parameter; the runtime does not collect a history or another store.
`predecessor_delivery` requires an input to equal the initial value or the preceding accessor's evaluated post-access value.
It does not assume that the input already equals the sequential reference value.
`lemma_inputs_match_reference` derives that equality by induction on log position, including tasks that read several objects.
`theorem_final_value_refinement` then proves that every last-accessor value equals its sequential reference value, preserving untouched objects.

The remaining runtime interpretation has three parts:

- Interpret `TaskEvaluation` as the actual deterministic body followed by faithful, ordered write application.
- Use registration's predecessor versions, exclusive permits, and the no-bypass assumption to justify `predecessor_delivery` for actual reads.
- After all tasks complete, use faithful application and the frame contract to identify the actual final store with `completed_value`.

These are explicit semantic assumptions and a written connection, not new `external_body` axioms or verified callback contracts.
The current callback API and store API remain unchanged.
The negative value test rejects stale predecessor values even with the correct log and deterministic evaluator.
