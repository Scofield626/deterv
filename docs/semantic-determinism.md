# Protocol theorem and conditional value determinism

`TrustedVdcState::finish` is the checked runtime theorem. The existing controller
state records registration order and successful worker completion tokens. Both
spawn variants use the same checked registration step: it advances registered
versions and appends the task's access set to the erased log. Its invariant
establishes each registered version as `INITIAL_VERSION` plus the log's access
count. Closing prevents later registration; harvest consumes each terminal slot
once. The final theorem requires successful completion of every logged task and
terminal permits matching the controller's registered versions and authorities.
It derives equality with `sequential_execution` without accepting an independent
log, count equation, or arbitrary completed-task set.

The pool and controller still have trusted contracts. The controller implements
trusted slot routing; registration updates the exclusive history in checked code.
The pool invokes closures within
their preconditions and transports successful results. The verified handoff
uses linear permits and one-shot publication/take capabilities. Each worker
acquires its entire access set before its body, applies its effects before
publishing any successor, and advances every accessed object's version, including
read-only accesses. The erased log binds actual task identities and footprints
to this registration order. These facts depend on the audited trusted shells;
they do not verify DashMap or crossbeam internals.

## Value argument (outside mechanization)

Assume the [task/store contract](task-semantics.md): the same initial map and
immutable inputs, a single backend per run, deterministic bodies, full declared
access footprints, no backend access through captured aliases or external
writers, faithful reads and ordered writes, and successful completion of every
task. Missing keys read as `None` in both executions.

Index tasks by their reference-log position. Induct on that index, without
assuming that the live concurrent store is a sequential prefix.

For task `k` and any object in its access set, consider the last earlier task
in the log that accesses that object. If there is none, the initial permit
protects the initial value. Otherwise task `k` receives the successor permit
only after that predecessor applies all its effects. By induction the
predecessor's resulting value is the reference value. Intervening reference
tasks do not access this object and therefore cannot change it.

Task `k` holds every access permit throughout its body and application. A later
accessor cannot acquire its permit until `k` publishes; an unrelated task cannot
touch the object under the footprint/no-bypass assumptions. This also keeps
objects acquired early stable while `k` waits for its other permits. Thus every
read sees the same value as the reference execution. Determinism gives the same
result and ordered write vector; faithful application gives the same resulting
values. Duplicate keys resolve to the last vector entry in both executions.
Read-only accesses preserve values while advancing versions. An empty-footprint
task has no store effects and still needs successful completion evidence.

After all tasks complete, each accessed object's last accessor leaves its
reference final value. Objects never accessed retain their initial values by
the store's frame contract. Hence the final maps agree pointwise. Two successful
runs satisfying the same assumptions therefore have equal final maps.

Physical inserts and per-object invariant updates need not occur simultaneously.
Compliant tasks cannot observe a partial application because publication follows
all writes. This is an observational argument under the stated assumptions,
not a mechanized atomic-batch or general linearizability theorem. Equal final
access counts alone would not prove equal values.

## Local application evidence

`StoreWitness` remains local evidence for the supplied effects. Its postcondition
records values for uniquely occurring keys; it is not a persistent snapshot or a
second value state machine. Mutation checks reject removing `store.apply` while
returning an unrelated witness, and applying an empty batch instead of the
supplied effects. Removing writes inside the trusted backend remains outside
Verus and requires backend auditing.

The Tokio implementation has no machine-checked refinement to this synchronous
runtime. Its bypass options and arbitrary async bodies are outside this result.
