# Refinement implementation plan

For the pessimistic runtime, the value argument targets final-store equality with sequential execution of the registration log, under the [task and store assumptions](task-semantics.md).
Task determinism remains an explicit assumption: equal declared input values and immutable inputs produce equal results and writes.
Versions identify predecessor accesses; versions alone do not establish equality of values.

`lemma_task_value_refinement` checks the induction over task positions in the reference log.
A written argument establishes its per-task premises for the pessimistic runtime.
For the optimistic runtime, `EpochOutput::lemma_serial_results` establishes them in Verus for callbacks that satisfy `deterministic_optimistic_task`.
It does not reorder runtime traces or require each intermediate store to equal a sequential prefix.
For example, independent tasks `T0: x = 1` and `T1: y = 1` may finish in either order.
Each task still produces its reference writes.

## Proof obligations and assumptions

1. **Predecessor identification.**
   The input version for an object equals `INITIAL_VERSION` plus its access count in the earlier log prefix.
   A zero count identifies the initial value.
   Otherwise, identify the last earlier accessor and prove that its output version is this input version.
   No intervening task accesses that object.
1. **Runtime ownership.**
   Registration, permit acquisition, application, and publication must preserve that predecessor relation within the same run and object authority.
   The task holds all declared permits while reading and applying writes.
   Completion evidence must follow application and publication, including for empty-footprint tasks.
1. **Task and storage assumptions.**
   State the [deterministic-task assumption](task-semantics.md#deterministic-task-assumption): equal declared inputs produce equal results and ordered writes.
   Keep no-bypass and faithful-storage assumptions separate.
1. **Final state.**
   State the written final-value conclusion separately from the existing verified version-and-completion theorem.

The pessimistic runtime states the deterministic-task assumption as the `deterministic_body` precondition of `Runtime::spawn`.
Equal declared input values and fixed immutable inputs must produce equal results and ordered write vectors.
The shared task value model and `lemma_task_value_refinement` now check the conditional induction independently of either runtime.
Runtime callers must establish the callback contract, read coverage, and input agreement with prior writes before using that theorem.
For the pessimistic runtime, final-value equality remains a written argument under these assumptions, outside the checked runtime theorem.
The deterministic-task assumption alone does not establish that actual reads equal reference inputs.
Do not model a changing shared store with an ordinary pure `view(&self)` function.
Any trusted storage or task adapter must state its assumptions in `verus-tcb.md`.

## GSM and runtime connection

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

## Review sequence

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
| 4 | Explicit deterministic-task assumption and written value argument | Keep determinism, no-bypass, and faithful storage separate; preserve the task API |
| 5 | Document the theorem boundaries and required paper corrections | Separate the checked runtime version theorem from the written value argument |

Slice numbers specify review order, not a requirement to add one module per slice.
Keep reference definitions in `framework/spec/`, model lemmas in `framework/proof/`, and runtime connections near their callers.
Extend `framework/proof/refinement.rs` only with obligations used by the composed theorem.
Add `framework/gsm.rs` only when the protocol design is established.
Do not add a runtime value mirror, a trace history, or an intermediate state machine without a proof obligation that needs it.

Run formatting, lint, Cargo tests, and Verus verification for each code slice.
Run verified runtime tests and the existing negative and mutation checks for changes to registration, permits, or commit contracts.
Cover initial values, read-only accesses, repeated accesses, multi-object dependencies, disjoint tasks, duplicate writes, empty footprints, and version overflow where relevant.
Use negative checks to ensure the connected contracts reject omitted application, wrong predecessor versions, and fabricated completion.
Passing the existing version proofs does not by itself establish the final-value theorem.

## Implemented foundation

Registration now proves that each prior cell carries its reference-prefix version.
`last_accessor` identifies the preceding access and excludes intervening accesses to the object.

`framework/gsm.rs` defines `ObjectVersion`, with one authority and one permit token per object instance.
These generated tokens replace the previous `GhostVarAuth` and `GhostVar` pair.
The authority remains inside the object's `AtomicInvariant`; its instance identity remains the permit's `auth_id`.
The existing handoff protocol transports the same permit through acquisition, commit, publication, and terminal collection.
`commit_one` invokes the generated `advance` transition and exposes that transition in its postcondition.
No additional trusted contract is introduced.

The global state is the mathematical product of the object protocols, not another mutable map held by the runtime.
`gsm::head` projects committed authorities and omits untouched initial entries, matching the sequential model's representation.
`gsm::lemma_init` and `gsm::lemma_next` prove initialization and the effect of one object transition, including preservation of other objects.
The verified two-object example composes actual `commit_one` calls with these projection lemmas.
`VdcState::finish` also proves that the GSM projection of harvested object states equals the sequential model's final version map.
This conclusion uses the existing terminal collection and access-count proof, rather than a global GSM execution trace.
The terminal object map is a pure projection of collected permits, not additional stored ghost state.

The commit-granularity decision is to retain per-object transitions.
The worker retains every permit until physical application and all version advances finish, before publishing successors.
This supports the written conditional value argument; no whole-task atomic ghost step is claimed.
Task completion remains a separate runtime obligation, and values remain outside the checked runtime final theorem.

## Current refinement boundary

Slices 1–3 establish predecessor versions, generated object-version transitions, and their runtime ownership path.
Slice 4 states the deterministic-task assumption; the framework now verifies the conditional value induction separately.
Connecting either runtime's execution evidence to all premises of that theorem remains separate work.
The runtime final theorem still proves versions and task completion, including the GSM projection of harvested permits.
It does not establish a global runtime-to-GSM execution trace or final stored-value equality.
The value argument requires deterministic task bodies, no bypass of declared accesses, and faithful storage.
These boundaries are described in [task semantics](task-semantics.md#conditional-value-determinism).

The refinement cleanup removes `DepState`, its identity projection, redundant version-theorem wrappers, and the unused determinism corollary.
The runtime constructs `ExecutionState` directly; one algebraic lemma proves equality from counts, completion, and well-formedness.
The GSM projection lemmas, access-count and predecessor lemmas, and sparse-map equality proof remain necessary.
