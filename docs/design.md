# Design

We present a framework for verifying deterministic execution of concurrent tasks.
Given a reference total order over tasks, the framework proves agreement of final versions and completion evidence. Equality of stored values additionally depends on the semantic assumptions and induction in [task-semantics.md](task-semantics.md).
The core abstraction is a Hoare-style boundary contract at the commit point, which decomposes the global determinism goal into independent per-object properties and connects them via refinement to a sequential reference execution.
The abstract framework below uses historical write/version terminology in pseudocode; the current runtime advances an version for every declared accessor, including readers.
The key results are tool-agnostic and rely only on Hoare logic, ghost variables, and quantifiers (PoWER).

## Overview

The design has three layers.
The *framework layer* (§Ghost State and Boundary Contract, §Refinement) defines the per-object ghost mechanism, the commit contract that workers invoke, and the refinement theorem connecting concurrent commits to sequential execution.
The *store-integrated exec API* (§Store-Integrated Exec API) unifies the trusted runtime effect (writing to a user-provided store) with the verified ghost advancement in a single call, using checked access sets and explicit restrictions on captured backend aliases.
An example implementation (§Example: Pessimistic Verified Runtime) instantiates these layers as a pessimistic, signal-based concurrent runtime verified end-to-end in Verus.

## Per-Object Local Reasoning

The central design decision is to represent each dependency as a versioned key `(O, v)` naming one object at one version.
Because each key names a single object, the dependency chain for each object is entirely independent: writers to object O form a version-ordered chain, and tasks that share no common objects have no dependency between them.
This decomposes the global determinism goal into independent per-object properties.
If object O has N writers in the reference order and each writer advances O's committed version by one, the final committed version equals `initial + N`, which is exactly the version produced by the last writer to O in the reference log.

This decomposition is the enabling decision for everything that follows: the ghost state stores one version per object (not per task or per key), the boundary contract reasons about one object at a time, the refinement proof lifts per-object equality to global equality, and, critically, the ghost mechanism splits authority per object so that workers commit independently with no shared mutable access.

## Ghost State and Boundary Contract

### Specification target

The determinism theorem is stated over `DepState`, a ghost map from objects to committed versions.
`DepState` is the *specification target*: the proof goal is expressed in terms of it, but workers never mutate `DepState` directly.
Whether a dependency `(obj, ver)` has been resolved is derived from the committed version by checking `ver <= head[obj]`, a pure function of the monotone `head` map.

```rust
ghost struct DepState {
    head: Map<ObjId, Version>,
}
spec fn resolved(s: DepState, obj: ObjId, ver: Version) -> bool {
    s.head.contains_key(obj) && ver <= s.head[obj]
}
```

By deriving resolution from `head`, the entire ghost state is O(objects), regardless of how many tasks execute.

### Per-object authority

Because dependency chains are independent per object, the ghost authority can be split per object as well.
The split follows a two-part pattern, adapted from PoWER's per-key authority design.

The first part is the *authority*: each object holds a `GhostVarAuth<Version>` inside an `AtomicInvariant`.
This is the single source of truth for that object's committed version.
The invariant makes the authority accessible from any thread, while the `AtomicInvariant` protocol ensures that only one thread can open it at a time.

```rust
tracked struct ObjVersionInner {
    tracked auth: GhostVarAuth<Version>,  // single source of truth, inside invariant
}
type ObjInvariant = AtomicInvariant<(ObjId, int), ObjVersionInner, ObjVersionPred>;
```

The second part is the *access permit*: each task carries one `AccessPermit` per written object, containing a `GhostVar<Version>` that must agree with the authority.
A access permit is a claim that says "I know this object is at version V, and I am authorized to advance it."
The access permit can only be used when its version matches the authority, and using it advances both to the next version atomically.

```rust
tracked struct AccessPermit {
    ghost obj: ObjId,
    tracked version: GhostVar<Version>,   // must agree with authority to advance
}
```

Access permits are linear: Verus's `tracked` mode enforces affine ownership at compile time, so passing an access permit by value into a function statically prevents any subsequent use.
This rules out double-advancement by the type system rather than by a runtime check.

### Per-object commit: the mechanism

The boundary operation that workers invoke is `commit_one`: a per-object commit that opens the invariant, asserts agreement between access permit and authority, and updates both to the next version.
Because each object's invariant is independent, workers writing disjoint objects call `commit_one` concurrently with no shared mutable access.

```rust
fn commit_one(
    Tracked(inv): Tracked<&ObjInvariant>,
    Tracked(permit): Tracked<AccessPermit>,
) -> (result: Tracked<AccessPermit>)
    requires permit.wf(), permit.obj == inv.constant().0,
             permit.version().value < u64::MAX,
    ensures  result@.version() == permit.version() + 1,
```

A task writing N objects calls `commit_one` N times, once per written object.
Each call's postcondition (advancing the version by one) establishes the precondition of the next writer to that object, whose access permit requires the version the prior writer just produced.
This creates a sequential inductive chain per object: the proof proceeds by induction over the reference total order despite concurrent execution.
Monotonicity (versions only increase) guarantees that a resolved dependency remains resolved, so a satisfied precondition cannot be invalidated by concurrent steps.

### Ordering obligation: the task permit

The per-object mechanism (`commit_one`) is intentionally minimal: it advances versions whenever the access permit matches the authority, but it says nothing about whether the task has the *right* to commit at this point in the execution.
Consider a task that reads object A and writes object B. The `commit_one` call for B only checks B's access permit version; nothing in that call verifies that A's writer has already committed.
A separate ghost structure, the `TaskPermit`, fills this gap by defining *when* a task may invoke the mechanism.

```rust
ghost struct TaskPermit {
    deps:   Map<ObjId, Version>,   // predecessor versions this task depends on
    writes: Set<ObjId>,            // objects this task will advance
}
```

The ordering obligation requires that all dependencies in the task permit are resolved before the task commits:

```rust
spec fn all_deps_resolved(s: DepState, permit: TaskPermit) -> bool {
    forall|obj| permit.deps.contains_key(obj) ==> resolved(s, obj, permit.deps[obj])
}
```

The task permit is also linear (`tracked`), preventing reuse.
The framework defines the obligation; the *runtime* discharges it.
In pessimistic systems, signal-based blocking ensures dependencies are resolved before the worker reaches `commit_one`; in optimistic systems, snapshot validation at commit time establishes the same condition.
In both cases, the per-object mechanism is identical; only the means of satisfying `all_deps_resolved` differs.
This separation is what makes the design mechanism-agnostic: the framework specifies what must hold (task permit precondition), the per-object mechanism does the work (`commit_one`), and the runtime provides the glue between them.

## Refinement

The per-object properties compose into a global refinement theorem.
The bridge between per-object access permit advances and the specification-level `DepState` is a refinement lemma: advancing each access permit independently produces the same version map as `advance_head`, the specification-level operation that bumps `head[obj]` by one for each written object.

```rust
proof fn lemma_advance_access_permits_refines_head(permits: AccessPermitList)
    ensures
        advance_access_permit_versions(permits) == advance_head(permits.versions(), permits.objs()),
```

This bridges one task's concurrent mechanism (N independent `commit_one` calls) to a single `advance_head` step over its write set.
Across tasks, the access permit is itself the serialization witness: each `commit_one` produces the unique permit at version v + 1 that the next writer to that object must consume before its own `commit_one`, so Verus's linear `tracked` mode makes the per-object commit chain a type-level invariant rather than a proof obligation.
Concurrent schedules interleave freely across disjoint objects while each object's commit sequence remains structurally serialized, allowing the determinism theorem to be stated purely in terms of per-object version agreement with the reference log.

The abstraction function that maps `DepState` to the sequential model is a direct projection: `head` *is* the committed state, requiring no extra computation:

```rust
spec fn abstraction(s: DepState) -> ExecutionState {
    ExecutionState { object_versions: s.head, executed_tasks: s.completed_tasks }
}

proof fn theorem_deterministic_execution(dep_state: DepState, log: Seq<Transaction>)
    requires
        forall|obj| per_object_version_correct(dep_state, log, obj),
    ensures
        abstraction(dep_state) == sequential_execution(log),
```

An inductive trace lemma (`lemma_inductive_n_tasks`) discharges the precondition: for any valid execution trace where each step applies `advance_head` with the transaction's write set, the per-object version correctness predicate holds for the final state.
No cross-object reasoning is needed; the global result follows directly from the per-object properties and the structure of the versioned-key abstraction.

## Store-Integrated Exec API

`CommitStore` supplies the backend and `StoreHandle` wraps its trusted reads and
application. The worker lends the task a `TaskStore` containing its declared
access list. `TaskStore::read` rejects an object outside that list. The callback
invocation is checked; the former `ReadOnly` cast and trusted `invoke_task_body`
wrapper have been removed.

The body returns a result and an ordered write vector. `writes_within_access`
checks that every written object is declared. The write set may be a strict
subset of the access set, including empty for a read-only task.
`commit_effects_concurrent` requires a permit for every written key. It calls
`store.apply`, obtains a `StoreWitness`, and advances all access permits before
publication. The witness records local application evidence; mutation tests
reject omitting the apply call or substituting an empty batch.

These checks constrain accesses through the task interface, not arbitrary
closure captures. A body can capture a raw backend or another store handle.
Deterministic bodies, complete read footprints, a single backend, and no access
through captured aliases or external writers remain explicit assumptions.
See [task-semantics.md](task-semantics.md) for the precise contract.

The backend performs ordered writes; the API does not promise a physically
atomic batch or a general linearization point. A compliant successor cannot
observe a partial batch because the worker holds all access permits until
application finishes. Final value equality follows from the separate
[semantic argument](task-semantics.md), outside Verus mechanization.

Access validation has runtime cost: each read scans the declared list, and
write validation scans it once per returned write. Ghost state is erased, but
that does not make these concrete checks free. The [comparison rerun](../results/review-followup-2026-09-25.txt) exercises protocol scheduling but performs no store reads or writes, so it cannot quantify access-check overhead.

## Example: Pessimistic Verified Runtime

We instantiate the framework as a pessimistic, signal-based concurrent runtime whose protocol and dispatcher refinement are checked by Verus.
The coordinator processes tasks in reference order (sequential spawn); workers execute concurrently.

### Authority transfer via token state machines

A pessimistic runtime must hand each object's access permit from one writer to the next.
We present this transfer as an instance of Verus's *token state machine* pattern (`tokenized_state_machine!`): each `(obj, seq)` slot carries its own one-shot SM whose lifecycle `Pending → Ready → Taken` matches the permit's own publish/take lifecycle, and whose transitions consume exactly the capabilities the runtime exchanges.

```rust
tokenized_state_machine! { AuthorityProtocol {
    field phase: Phase,                      // Pending | Ready | Taken
    field authority: Option<AccessPermit>,    // stored while phase == Ready
    field publish_cap: Option<()>,           // one-shot capability for publisher
    field take_cap: Option<()>,              // one-shot capability for successor

    transition!{ publish(p: AccessPermit) { /* Pending → Ready, store p */ } }
    transition!{ take() -> AccessPermit    { /* Ready → Taken, yield authority */ } }
}}
```

The alignment between SM lifecycle and permit lifecycle is the design's leverage point.
Each transition fires at most once because `publish_cap` and `take_cap` are linear tokens consumed on use, and the SM invariants, derived mechanically from the transition definitions, tie the stored `authority` to the slot's `(obj, seq, auth_id)` whenever the slot is `Ready`.
A successor therefore withdraws the exact `AccessPermit` that the predecessor deposited, never a reconstruction, so no trusted step bridges wait-and-commit at the task boundary.
Per-slot SM instances compose with the per-object ghost authority of §Ghost State and Boundary Contract through the `auth_id` field: a taken permit is immediately proof-ready for `commit_one`, and the runtime's `wait_and_take → commit_effects_concurrent → publish_permit` sequence realizes one step of the authority chain without any intermediate lemma.

**Reusability boundary.**
All pessimistic runtimes share the same permit-passing shape (become eligible for `(obj, seq)`, take the permit, cross the commit boundary, publish the advanced permit for `(obj, seq + 1)`), so the authority-transfer SM stays constant across runtime variants that differ only in how they compute dependencies or index slots.
Optimistic runtimes become eligible by snapshot validation rather than slot waiting, so they should reuse the shared framework boundary (`commit_effects_concurrent`) but not this per-slot SM.

**Lifecycle.**
The shared spawn path registers tasks in reference order and records that log
in the existing controller state. Each worker acquires all prior access permits, removes its
acquired prior cells, invokes the body through `TaskStore`, validates returned
writes, applies effects, advances permits, and publishes successor authority.
Only then does it return a `TaskCompletion`. Successful joins transport that
evidence through `TaskHandle::join_with_state`; failed joins do not establish completion.

**Ghost state at each phase.**
At registration, the coordinator computes the prior and next authority slots and
returns the matching `AuthorityCell`s plus their one-shot SM tokens.
Initial-version permits are pre-published into `(obj, INITIAL_VERSION)` cells at
setup time, so every worker acquires authority the same way: by waiting on and
taking the exact permit from its prior cells.
At commit, each object's access permit is advanced through its `ObjInvariant`
via `commit_one`, and the store receives a single batched `apply` call.

**Progress.**
The result is conditional on successful completion, not a liveness guarantee.
Dependencies point backward in reference order, but acyclicity alone is
insufficient: a rejected or panicking task may already hold permits and strand
successors. Closing prevents new registration; it does not wait for workers.
Harvest can block until the final accessor publishes.

**Trust surface.**
The pool, controller map operations, blocking substrate, and store retain
trusted contracts. Genesis authority bookkeeping is checked. Cleanup requires
acquired permits and checks concrete cell identity. See the current
[trusted-code inventory](verus-tcb.md) for the complete boundary.

**Verification chain.**
Registration maintains each object's version as its initial version plus the
access count in the controller's private log. Workers transfer exact linear
permits and return completion evidence only after application and publication.
Closing freezes registration; harvest consumes terminal capabilities once.
`TrustedVdcState::finish` derives the version-only sequential state from these
counts, harvested versions, and successful completion of every logged task.
It does not take an independent log/count correspondence as a premise.
This machine-checked protocol theorem and the conditional value argument are
distinct claims; equal versions alone do not establish equal stored values.
