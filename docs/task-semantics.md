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

Invocation of the task body is verified and requires its `TaskBody::callable` condition for every borrowed task facade.
Ordinary closures retain their existing precondition and make no formal value claim.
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

`DeterministicTask::new(body, Ghost(semantics))` binds a callback to one fixed specification function of type `TaskSemantics<Value, Result>`.
Verus requires the callback's postcondition to establish that function's result and ordered writes for every invocation.
Immutable task parameters belong in the function's captures and must agree across compared runs.
An application can prove this postcondition or supply an explicitly trusted task implementation through `TaskBody`.

`TaskStore::inputs()` records the declared values for one invocation, including `None` for absent objects.
The facade borrows all declared permits, preventing their advancement or handoff while the facade remains in use.
Its trusted constructor and read operation connect that snapshot to physical reads under faithful-storage and no-bypass assumptions.
The worker proves the task's output contract, applies those exact writes, and retains the input snapshot, writes, and `StoreWitness` in `TaskCompletion<Value>`.
`TaskHandle<Result, Value>::join_with_completion` exposes the output contract and exact ordered batch recorded by the application witness.
This historical batch includes duplicate keys; it does not describe current values after successor tasks run.
The [refinement test](../tests/verified_runtime/refinement.rs) checks this connection for tasks that copy a predecessor value, then consumes completion in the existing version proof.

The local task contract does not assert that concurrent execution supplies the reference input values.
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
Compliant tasks cannot observe partial application because the worker holds all access permits until after application.
This argument neither assumes a live store equal to a sequential prefix nor establishes general linearizability.
Equal final access counts alone are insufficient.
`StoreWitness` supplies local evidence for the intended writes; mutation checks reject an omitted apply call or an empty batch substituted for those writes.
The implementation of reads and writes to shared store state remains trusted.
The separate Tokio runtime has no machine-checked refinement to this verified runtime.

See the [refinement implementation plan](refinement-plan.md) for the GSM design, implementation stages, and acceptance criteria.
