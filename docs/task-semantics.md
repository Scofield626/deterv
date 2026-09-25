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
The final-value semantic argument requires all of the following workload and
backend assumptions, beyond the checked version protocol:

- Runs use the same initial map, ordered task list, and immutable task inputs.
  All tasks in one run share one backend; another run must not mutate it.
- Each task is a deterministic function of its immutable inputs and the values
  of objects in its declared access set. Missing objects are represented by
  `None`; defaults must be deterministic and identical in both executions.
- Bodies access the active store only through their supplied facade and returned
  effects. Captured backend aliases, other store handles, external writers,
  nondeterministic I/O, clocks, and randomness are excluded. The embedding must
  keep backend ownership private and audit captures; Rust closure types alone
  cannot establish this no-bypass assumption.
- Backends faithfully return the current value and apply the supplied writes
  in vector order, leaving all other keys unchanged. Duplicate keys therefore
  have last-write-wins semantics. The local `StoreWitness` intentionally promises
  values only for keys appearing once; it is not a whole-store snapshot.
- Successful completion includes application and successor publication, including
  tasks with empty access sets. Panicked or incomplete runs have no final-value
  conclusion.

Individual physical inserts and invariant updates are not an atomic batch.
Exclusive ownership of the full access set prevents compliant tasks from
observing a partial application. Final access counts alone do not establish
equal values; that conclusion additionally needs the access ordering and the
equal-input induction over tasks in log order.
