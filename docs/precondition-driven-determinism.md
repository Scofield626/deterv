# Precondition-Driven Verification of Deterministic Execution

## 1. The Problem

Many systems require *deterministic execution*: given the same set of
tasks and a total order over them, the final observable state must be
identical regardless of the concurrency schedule used at runtime. This
property is critical in state-machine replication, deterministic
databases, and blockchain execution engines, where replicas must agree
on outcomes despite executing transactions concurrently.

Proving determinism for concurrent execution is hard. The standard
approach—enumerating interleavings or constructing a simulation
relation over every possible schedule—scales poorly. Even
linearizability-based arguments require identifying linearization
points within concurrent operations, which couples the proof to
implementation details.

We observe that practical deterministic execution systems share a
common structure: each task's execution is *gated* by a dependency
resolution phase that ensures ordering constraints are met before
side effects are produced. We exploit this structure to propose a
verification technique that avoids interleaving-based reasoning
entirely.

## 2. Insights

Deterministic execution schemes differ mainly in how they reach a
safe commit point for each task or transaction. In pessimistic
designs, i.e., *schedule-execute*, the runtime schedules tasks via
dependency analysis or ordered locking, then execution runs
concurrently when dependencies are satisfied. In optimistic ones,
i.e., *execute-validate-commit*, the runtime speculatively performs
parallel execution, then sequentially validates whether effects can be
committed. Pessimistic approaches rely on predefined read/write sets
on shared state, so once execution proceeds it will commit; optimistic
ones bypass that assumption at the cost of introducing aborts and
re-execution on conflicts.

Despite these differences, both schemes share a common structure: each
task is gated by a dependency resolution mechanism that ensures
ordering constraints are met before effects are produced. In other
words, each task has an *execution boundary* (or *effects boundary*):
the moment the system commits to producing externally visible effects
on shared state and unblocks successor tasks. At this boundary,
ordering constraints must hold, and the boundary acts as the
linearization point of effect commitment.

```
  runtime resolution (trusted, unverified)       exec boundary (verified)
  ┌────────────────────────────────────────┐    ┌─────────────────────────┐
  │ strategy-specific mechanism:           │    │ produce effects         │
  │   .await  /  validate  /  re-execute   │───>│ resolve successor deps  │
  └────────────────────────────────────────┘    └─────────────────────────┘
  deps: may or may not be met                    deps: resolved
  (runtime works toward resolution)              (guaranteed by precondition)
```

We identify that this boundary is where verification hooks in, via a
Hoare-style contract, when we treat the effects boundary as the only
operation allowed to publish state changes. The boundary's
precondition encodes exactly the ordering facts that must already
hold—predecessor dependencies being resolved or an optimistic snapshot
still being valid. Its postcondition commits the task's effects and
resolves the successor dependency slots, thereby establishing the
preconditions of downstream tasks.

This contract is mechanism-agnostic in shape: pessimistic waiting and
optimistic validation are both just different ways to ensure the same
precondition before crossing the boundary. As a result, determinism
can be proved as a sequential inductive chain over boundary calls
rather than by reasoning about runtime interleavings. The runtime
resolution phase remains outside the proof; the verified boundary
contract provides a small, stable interface that the implementation
must satisfy.

## 3. Ghost State Design

The Hoare-style exec-boundary contract requires ghost state to track
dependency progress. The design of this ghost state is the foundational
abstraction that makes the proof tractable.

### 3.1 Key = (ObjId, Version) — The Per-Object Decomposition

The synchronization key is a pair `(ObjId, Version)`. This is the
central design decision that enables every subsequent proof step.

**Per-object local reasoning.** Because each key names a specific
object at a specific version, dependency chains decompose per-object.
Reasoning about object O's version history never involves object P.
Each object's writers form an independent chain ordered by version.

**Partial order from the reference total order.** Given a reference
total order T1 < T2 < T3 over tasks, if T1 writes object O producing
version v1 and T2 later writes O, then T2 depends on key `(O, v1)`.
Only tasks that *conflict* on the same object share keys; non-
conflicting tasks have no ordering dependency between them. This is
precisely the dependency derivation operation: for each object a task
touches, look up who wrote the previous version (yielding a prior
key) and register the next version (yielding a successor key).

**Monotonicity.** Once a key is resolved, it stays resolved. This
per-key monotonicity is what makes the inductive proof chain work: a
satisfied precondition cannot be invalidated by concurrent steps.

**Refinement bridge.** The final determinism theorem reduces to: for
every object O, `committed_version(O) == last_writer_version(log, O)`.
This per-object decomposition is *enabled* by the key abstraction—
without it, the refinement would require global cross-object reasoning.

### 3.2 The Ghost State

The ghost state has two components: a shared `DepState` tracking
per-object progress, and ephemeral `Permit` tokens carried by
individual tasks.

```verus
ghost struct DepState {
    head: Map<ObjId, Version>,   // committed version per object (monotone)
}

ghost struct Permit {
    deps:   Set<(ObjId, Version)>,  // required predecessor versions (ephemeral)
    writes: Set<ObjId>,              // objects this task writes (ephemeral)
}
```

**`DepState`** is the shared ghost state—one version number per
object, representing how far that object's commit chain has advanced.
It grows monotonically: each exec-boundary call advances entries, never
decreases them.

**`Permit`** is an *ephemeral linear token* held by a single task and
consumed at the exec boundary. It carries the task's dependency
requirements and write set. Because it is linear (not duplicable), it
cannot be reused—each task gets exactly one permit, and it is
destroyed when the task crosses the boundary.

**Resolved is derived, not stored.** Whether a key `(obj, ver)` has
been resolved is a pure function of the committed version:

```verus
spec fn resolved(s: DepState, k: (ObjId, Version)) -> bool {
    let (obj, ver) = k;
    s.head.contains_key(obj) && ver <= s.head[obj]
}
```

A key is resolved iff the object's committed version has reached or
passed that version. No per-key map or per-task record is needed. This
eliminates the need for explicit dependency-status tracking, task-
predecessor maps, or completed-task sets—the single `head` map
encodes everything the proof requires.

**Why this is sufficient.** For final-state determinism, the proof
goal is `head[obj] == expected_version(obj)` for all objects. We never
need to ask "was task T completed?"—we only need to ask "has object O
reached version V?" The `Permit` carries each task's dependency and
write information ephemerally and is consumed at the boundary, so no
global per-task record accumulates. Ghost state has no garbage
collection, so avoiding accumulation matters: the `head` map stores
O(objects) entries regardless of how many tasks execute, versus
O(tasks + versions) for designs that record per-task and per-key
state globally.

### 3.3 The Ordering Invariant

The ordering invariant—every completed task's predecessors were
resolved when it crossed the boundary—is *enforced structurally* by
the Permit precondition, not maintained as an explicit predicate over
accumulated records.

Every call to `complete_and_publish` requires that all keys in
`permit.deps` are resolved (i.e., their versions are at or below the
object's committed version). This is checked at the boundary, not
stored after the fact. Since `resolved` is monotone (`head` only
grows), a key that was resolved at boundary-crossing time remains
resolved forever. The invariant is implicit: it was true at each
boundary crossing, and monotonicity guarantees it remains true
thereafter.

This is the ghost-economy principle: **don't accumulate per-task or
per-version records globally unless you absolutely must.**

## 4. The Exec-Boundary Contract

### 4.1 The Universal Hoare Triple

The exec-boundary operation consumes a `Permit` and advances the
committed versions. In Verus pseudocode:

```verus
fn complete_and_publish(
    tracked &mut self,                     // &mut DepState
    Tracked(permit): Tracked<Permit>,      // consumed (linear)
)
    requires
        forall|k: (ObjId, Version)|
            permit.deps.contains(k) ==> resolved(old(self), k),
    ensures
        // Written objects advance by exactly 1
        forall|obj: ObjId| permit.writes.contains(obj) ==>
            self.head[obj] == old(self).head[obj] + 1,
        // Non-written objects unchanged
        forall|obj: ObjId| !permit.writes.contains(obj) ==>
            self.head[obj] == old(self).head[obj],
```

- **Precondition**: all predecessor keys are resolved—the ordering
  constraints for this task are met.
- **Postcondition**: the committed version advances by 1 for each
  written object, resolving successor tasks whose deps reference those
  versions. Non-written objects are untouched.
- **Linear consumption**: the `Permit` is consumed (moved in), so it
  cannot be reused. This prevents double-advancement.

This contract is strategy-agnostic. The same `requires`/`ensures`
holds regardless of whether the runtime used pessimistic blocking,
optimistic validation, or any other mechanism to reach this point.

**The +1 discipline.** Each writer to object O advances `head[O]` by
exactly 1. If the k-th writer (in reference order) to O completes,
then `head[O]` becomes `initial + k`. The (k+1)-th writer's permit
has dep `(O, initial + k)`, which requires `initial + k <= head[O]`—
exactly what the k-th writer's postcondition established. This gives
uniqueness without a separate `next_writer` map: at any point,
`head[O] + 1` is the next version to be produced for object O, and
only the task holding the permit for that write can advance it.

### 4.2 Pessimistic Instantiation

In a pessimistic (schedule-execute) system, the full lifecycle is:
mint permit → await resolution → execute → publish.

```verus
fn pessimistic_lifecycle(
    dep_state: tracked &mut DepState,
    task_id: TaskId,
    obj_versions: Seq<(ObjId, Version)>,
    body: &mut impl ExecBody,
)
{
    // 1. Dependency computation (derived from reference order)
    //    For each object the task touches, look up the previous writer's
    //    version (prior dep) and compute this task's write version.
    let (prior_deps, write_objs) = derive_deps(task_id, obj_versions);

    // 2. Mint permit (ghost): encode deps + writes as a linear token
    let tracked permit = Permit { deps: prior_deps, writes: write_objs };

    // 3. Runtime resolution (trusted, unverified): block until deps met
    for (obj, ver) in prior_deps {
        runtime { await_until(dep_state.head[obj] >= ver); }
    }
    // --- at this point: resolved(dep_state, k) for all k in deps ---

    // 4. Execute business logic (effects boundary)
    body.run();

    // 5. Publish (verified): advance committed versions + consume permit
    proof { dep_state.complete_and_publish(permit); }
    // --- postcondition: head[obj] advanced for written objects ---

    // 6. Runtime wake: unblock waiting successors
    for obj in write_objs {
        runtime { wake_waiters(obj); }
    }
}
```

The `await_until` in step 3 is the runtime resolution—it blocks the
task until the committed version has reached the required version.
This mechanism is *trusted but unverified*: the proof depends only on
the `complete_and_publish` precondition being met when step 5 executes.
If the runtime is buggy and lets a task through too early, the ghost
transition's `requires` clause would fail to verify.

### 4.3 Optimistic Instantiation

In an optimistic (execute-validate-commit) system, tasks execute
speculatively and validate at commit time:

```verus
fn optimistic_lifecycle(
    dep_state: tracked &mut DepState,
    task_id: TaskId,
    body: FnOnce(Snapshot) -> Result,
)
{
    // 1. Take snapshot + speculative execution (runtime)
    let snapshot = take_snapshot();
    let result = body(snapshot);

    // 2. Runtime resolution (trusted): validate snapshot still current
    let valid = validate_read_set(snapshot);
    if !valid { abort_and_retry(); return; }
    // --- snapshot validity ⟹ ordering constraints hold ---

    // 3. Mint permit from validated snapshot
    let write_objs = result.written_objects();
    let tracked permit = Permit {
        deps: snapshot.version_deps(),   // (obj, ver) for each read object
        writes: write_objs,
    };

    // 4. Commit boundary (verified): advance committed versions + consume permit
    proof { dep_state.complete_and_publish(permit); }
    // --- postcondition: head advanced for written objects ---
}
```

The optimistic case encodes snapshot validity into the permit's deps:
if the snapshot read object O at version V, then `(O, V)` is a dep
that requires `V <= head[O]`. A valid snapshot (no intervening writes
since the read) implies this condition holds. The precondition differs
in *how* the deps are derived—from snapshot validation rather than
from explicit predecessor analysis—but the boundary contract is
identical.

### 4.4 The Inductive Proof Chain

Each task's postcondition establishes the next task's precondition:

```
Task T1 writes object O:  complete_and_publish(permit1)
  pre:  resolved(dep_state, k) for all k in permit1.deps   // T1 has no deps on O
  post: head[O] == initial + 1

     ... runtime resolves T2's deps (head[O] >= initial + 1) ...

Task T2 writes object O:  complete_and_publish(permit2)
  pre:  resolved(dep_state, (O, initial+1))                 // initial+1 <= head[O] ✓
  post: head[O] == initial + 2                               ← from T1's postcondition

     ... runtime resolves T3's deps (head[O] >= initial + 2) ...

Task T3 writes object O:  complete_and_publish(permit3)
  pre:  resolved(dep_state, (O, initial+2))                 // initial+2 <= head[O] ✓
  post: head[O] == initial + 3                               ← from T2's postcondition
```

The proof is sequential—induction over the reference total order—
despite the execution being concurrent. Monotonicity ensures
irrevocability: `head[O]` only increases, so once `ver <= head[O]`,
it stays true. A satisfied precondition cannot be invalidated by a
concurrent step. Tasks writing *different* objects are completely
independent—their permits touch disjoint entries in `head`, so they
commute freely with no ordering dependency.

### 4.5 Permit Creation and Trust

A natural question: who mints `Permit` tokens, and how do we know the
deps are correct?

Permit correctness follows from the same ordering discipline that the
runtime already enforces—the trusted runtime resolution phase
processes tasks in reference order, so it naturally produces correct
deps:

**Pessimistic (schedule in reference order).** The scheduler processes
tasks in reference total order. When it schedules task T, it consults
the dependency map to find, for each object T touches, which task last
wrote that object and at what version. Because scheduling proceeds in
order, the map reflects all predecessors of T. The permit is minted
with deps equal to those predecessor versions. The trust assumption is
that the scheduler *adheres to the reference order*—i.e., it
schedules T only after all tasks earlier in the reference order that
conflict with T have been scheduled (and their keys registered). This
is exactly what `get_prior_dependency_and_update` does: it atomically
looks up the prior writer and registers the current task's next
version.

**Optimistic (validate in reference order).** Tasks execute
speculatively in any order, but *validation and commit happen in
reference order*. When task T reaches the validation point, the
runtime checks that T's read snapshot is still current. If validation
passes, the snapshot versions become the permit's deps—they are
correct because no conflicting write has been committed between
snapshot and validation. The trust assumption is that the validator
*commits in reference order*—i.e., it does not commit T before all
earlier conflicting tasks have committed.

In both cases, the trust boundary is the runtime ordering discipline
(scheduling order or validation order). The proof does not verify the
runtime ordering discipline; it assumes the permit's deps are correct
and verifies that the exec-boundary contract preserves the invariant.

## 5. From Per-Object Determinism to Global Refinement

The ghost state and exec-boundary contract establish that tasks
execute in an order consistent with the reference total order. The
remaining step is to show that the *final state* is deterministic—
identical to the state produced by sequential execution in reference
order.

### 5.1 Per-Object Property

For each object O independently, the dependency chain ensures:

> The committed version `head[O]` equals the version produced by the
> last writer to O in the reference log.

This follows directly from the per-object dependency chain and the +1
discipline. If the reference log has N writers to object O (producing
versions `initial+1, initial+2, ..., initial+N`), then after all N
complete, `head[O] == initial + N`. The last writer's version is
`initial + N`. No reasoning about other objects is needed.

More precisely, for each object:

```verus
spec fn per_object_version_correct(
    dep_state: DepState,
    obj: ObjId,
    log: Seq<Transaction>,
) -> bool {
    let n_writers = count_writers(log, obj);
    dep_state.head[obj] == initial_version + n_writers
        // equivalently: head[obj] == last_writer_version(log, obj)
}
```

### 5.2 The Lifting Lemma

The per-object properties compose to global refinement:

```verus
proof fn per_object_properties_lift_to_refinement(
    dep_state: DepState,
    log: Seq<Transaction>,
)
    requires
        log_well_formed(log),
        forall|obj: ObjId| per_object_version_correct(dep_state, obj, log),
    ensures
        abstraction(dep_state) == sequential_execution(log),
```

The proof is structurally simple: both sides agree on
`get_version(obj)` for every object (by the per-object hypothesis).
Extensional equality follows—the abstract state and the sequential
execution produce identical version maps.

No cross-object reasoning is needed. This is a direct consequence of
the key abstraction: because dependency chains decompose per-object,
the refinement proof does too.

### 5.3 The Abstraction Function

The abstraction function is a direct projection:

```verus
spec fn abstraction(dep_state: DepState) -> SequentialState {
    SequentialState {
        object_versions: dep_state.head,   // head IS the committed state
    }
}
```

The committed version map `head` directly *is* the abstract state—no
computation of "maximum committed version across completed tasks" is
needed. The abstraction function is a projection, not a computation.
This is the payoff of the ghost state design: it is already in the
shape needed for the refinement theorem.

## 6. Discussion

**Why the exec boundary, not earlier.** A natural but incorrect
approach is to place the precondition at an earlier point—e.g.,
requiring all dependencies to be resolved before the task is spawned.
This does not match how concurrent systems work: at spawn time,
predecessor tasks may not have finished, and in optimistic systems
execution proceeds speculatively without waiting. The exec boundary is
the earliest point at which the system *must* have established
ordering constraints, and it is the latest point at which the proof
can intervene before side effects are produced. This makes it the
correct—and only—place for the precondition.

**Comparison with linearizability.** Linearizability proofs require
identifying a linearization point for each operation within its
concurrent execution window. Our approach avoids this: the
precondition asserts ordering at the exec boundary, and the ghost
state guarantees that this assertion is consistent with the reference
total order. The linearization point is, in effect, the exec-boundary
call itself.

**Monotonicity as the enabling property.** The technique relies on
monotonicity of the ghost state: `head` only advances, so `resolved`
is monotone by construction. A precondition proved at one point in
time remains valid at all future points. Systems with non-monotonic
state (e.g., rollback-based concurrency control) would require
additional machinery to handle precondition invalidation.

**Ghost state economy.** Ghost state has no garbage collection—once an
entry is added, it stays forever. A design that stores per-key
resolution flags, per-task dependency sets, and per-task completion
records accumulates O(tasks + versions) ghost entries. The `DepState`
design stores O(objects) entries regardless of how many tasks execute.
For a system processing millions of tasks over thousands of objects,
this difference matters for proof complexity and verifier performance.
The principle: *don't accumulate per-task or per-version records
globally unless you absolutely must.*

**Trusted boundary.** The runtime resolution mechanism (await
channels, condition variables, optimistic validation) is outside the
verification boundary. This is deliberate: the ghost-level proof does
not depend on the runtime mechanism being correct—it depends only on
the exec-boundary preconditions being met when `complete_and_publish`
is called. The runtime mechanism is a performance optimization or
speculation strategy, not a correctness requirement.

**Permit linearity.** The `Permit` must be linear (consumed at the
boundary, not duplicable). If a permit could be duplicated, two tasks
could each advance `head[O]` using the same deps, violating the +1
discipline. In Verus, `Tracked<Permit>` enforces this: the compiler
ensures the permit is moved into `complete_and_publish` and cannot be
used again.

**Separation of concerns.** The ghost state and Hoare contracts are
reusable across any system that implements the dependency-resolution
pattern. The abstraction function is a direct projection. Adopting a
new concurrency control strategy requires only a new runtime
resolution mechanism and a proof that it establishes the exec-boundary
precondition—the ghost state, contracts, and refinement theorem are
reused as-is.
