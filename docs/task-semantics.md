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
The separate Tokio runtime has no machine-checked refinement to this synchronous runtime.

## Incremental refinement plan

The target is final-store equality with sequential execution of the registration log, under the assumptions above.
Task determinism remains an explicit assumption: equal declared input values and immutable inputs produce equal results and writes.
Versions identify predecessor accesses; versions alone do not establish equality of values.

The proof will use induction over task positions in the reference log.
It will not reorder runtime traces or require each intermediate store to equal a sequential prefix.
For example, independent tasks `T0: x = 1` and `T1: y = 1` may finish in either order.
Each task still produces its reference writes.

### Proof obligations

1. **Predecessor identification.**
   The input version for an object equals `INITIAL_VERSION` plus its access count in the earlier log prefix.
   A zero count identifies the initial value.
   Otherwise, identify the last earlier accessor and prove that its output version is this input version.
   No intervening task accesses that object.
1. **Runtime ownership.**
   Registration, permit acquisition, application, and publication must preserve that predecessor relation within the same run and object authority.
   The task holds all declared permits while reading and applying writes.
   Completion evidence must follow application and publication, including for empty-footprint tasks.
1. **Value correspondence.**
   Earlier tasks produce their reference writes by induction on log position.
   Faithful reads, exclusive ownership, and the frame contract give the next task its reference input values.
   Determinism gives its reference writes; ordered application handles duplicate write keys.
   Read-only accesses preserve values while advancing versions.
1. **Final state.**
   Once every task completes, each object's last accessor leaves its reference final value.
   Untouched objects retain their initial values.
   State the resulting value theorem separately from the existing verified version-and-completion theorem.

The value argument currently remains outside Verus.
To check this induction in Verus, introduce only the semantic relations needed to connect observed inputs, deterministic evaluation, and applied writes.
Do not assume that actual reads already equal reference reads: that is an obligation of the induction.
Do not model a changing shared store with an ordinary pure `view(&self)` function.
Any trusted storage or task adapter must state its assumptions in `verus-tcb.md`.

### GSM and runtime connection

IronSync defines the global state machine (GSM) by composing distributed ghost resources, including resources in transit.
Its localized transitions preserve resources outside the participating footprint.
See [IronSync, sections 3.3 and 6.1](https://www.usenix.org/system/files/osdi23-hance.pdf) and the [Node Replication source study](ref/node-replication-refinement.md).
We will adopt this connection between runtime resources and protocol transitions without copying Node Replication's trace-level linearization proof.

The reusable GSM belongs in `framework`; runtime-specific permit transfer stays in `verified_rt::authority_protocol`.
Its committed versions must describe the same resources that workers acquire and advance.
The controller's registration map describes expected future versions, and terminal harvesting describes completed execution.
Neither map alone defines the live committed state.
A global executable `head()` accessor is not required.

First specify initialization, permitted version transitions, and their invariant against the existing ownership interfaces.
Keep authoritative/fragment agreement wherever it discharges an actual obligation.
If generated GSM tokens replace those resources, remove the superseded representation rather than maintaining independent version records.
Preserve object and run identity through initialization, handoff, advancement, and terminal collection.
Task completion must remain bound to the registered task and its executed worker path.

Whole-task atomic ghost commit is a separate decision.
The paper currently claims it, but the final-value induction can use exclusive footprint ownership through application and publication.
Before changing commit granularity, verify a small multi-object example on the pinned Verus toolchain and identify the obligation it simplifies.
Do not add dynamic invariant-opening machinery solely to match the paper's wording.
If per-object transitions suffice, retain them and revise that claim in the paper.

Keep access versions: every declared access advances the version, including read-only accesses.
Distinguish these advances from changes to stored values.
Writer-only versions and concurrent reader sharing are outside this series.

### Review sequence

Each PR must contain fewer than 500 added plus deleted lines, including documentation and tests, relative to its stated base.
Start from the latest `verus` branch containing merged PR #32.
Dependent PRs must name their parent; recheck the diff when the parent merges.
Open dependent PRs as each slice passes verification so review can proceed through the stack.
Split a step further when necessary, but keep each PR independently verifiable.

| Slice | Deliverable | Acceptance |
|---|---|---|
| 1 | This plan, predecessor lemmas, and registration's connection to reference input versions | Initial and last-accessor cases verify; returned prior cells match reference versions |
| 2 | Minimal GSM transition design and its connection to the existing authorities or replacement tokens | Initialization and transition invariants verify; document the commit-granularity decision |
| 3 | Runtime integration through handoff, commit, completion, and final collection | The actual worker path uses the GSM resources; wrong object/run and duplicate use are rejected |
| 4 | Minimal task and storage semantic contracts, followed by the log-position induction | Derive reference inputs and writes; keep determinism and faithful storage assumptions explicit |
| 5 | Compose the final theorem and align existing documentation and the paper | Clearly separate verified guarantees, trusted contracts, and any remaining written argument |

Slice numbers specify review order, not a requirement to add one module per slice.
Keep local model lemmas with `framework/spec/sequential.rs` and runtime connections near their callers.
Extend `framework/refinement.rs` only with obligations used by the composed theorem.
Add `framework/gsm.rs` only when the protocol design is established.
Do not add a second value store, a trace history, or an intermediate state machine without a proof obligation that needs it.

Run formatting, lint, Cargo tests, and Verus verification for each code slice.
Run verified runtime tests and the existing negative and mutation checks for changes to registration, permits, or commit contracts.
Cover initial values, read-only accesses, repeated accesses, multi-object dependencies, disjoint tasks, duplicate writes, empty footprints, and version overflow where relevant.
Use negative checks to ensure the connected contracts reject omitted application, wrong predecessor versions, and fabricated completion.
Passing the existing version proofs does not by itself establish the final-value theorem.
