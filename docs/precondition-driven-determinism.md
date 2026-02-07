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

## 2. Key Insight: The Exec Boundary as the Proof Obligation

Every concurrent deterministic execution system—regardless of its
concurrency control strategy—has a critical point in each task's
lifecycle that we call the **exec boundary**: the moment at which the
system commits to producing the task's side effects. Before this
point, the task's ordering constraints may or may not be met. At this
point, they must be.

```
  runtime resolution (trusted, unverified)       exec boundary (verified)
  ┌────────────────────────────────────────┐    ┌─────────────────────────┐
  │ strategy-specific mechanism:           │    │ produce effects         │
  │   .await  /  validate  /  re-execute   │───>│ resolve successor deps  │
  └────────────────────────────────────────┘    └─────────────────────────┘
  deps: may or may not be met                    deps: Resolved
  (runtime works toward resolution)              (guaranteed by precondition)
```

What happens *before* the exec boundary is strategy-specific and
varies widely: a pessimistic system registers dependencies and awaits
their resolution; an optimistic system executes speculatively and
validates at commit time; a hybrid re-executes until convergence.
These mechanisms are the *runtime resolution* phase—they are what
establish the ordering constraints, but they are outside the
verification boundary.

The central insight is that **the ordering invariant needed for
determinism can be encoded as a precondition on the exec-boundary
API**, and that **each task's exec-boundary postcondition establishes
the exec-boundary precondition of its successors**. The runtime
resolution mechanism is trusted but unverified—the proof depends only
on the contract at the exec boundary, not on how the runtime gets
there.

## 3. The Exec-Boundary Contract

Consider a system where tasks produce side effects on shared objects.
Determinism requires that for any two tasks T1 < T2 (in the
reference total order) that conflict on an object, T1's effects are
visible before T2's effects are committed. We state this as a
precondition on the exec-boundary API:

```
fn execute_and_resolve(task_id, successor_keys)
  requires
    // Ordering: all predecessor deps are resolved
    forall k in deps(task_id):
      dep_status[k] == Resolved
    // Structural: successor slots exist
    forall k in successor_keys:
      dep_status[k] exists
  ensures
    task_id in completed_tasks
    forall k in successor_keys:
      dep_status[k] == Resolved             // successors unblocked
```

The precondition asserts that all of the task's ordering constraints
have been met (`dep_status[k] == Resolved` for each predecessor
key). The postcondition resolves the task's own successor keys,
enabling downstream tasks. This contract is the same regardless of
strategy—the only variation is in *what constitutes a predecessor
key* and *how the runtime establishes `Resolved`*.

For example, in an optimistic system the exec boundary is the commit
point, and the precondition additionally encodes snapshot validation:

```
fn commit_and_resolve(task_id, read_versions, successor_keys)
  requires
    // Validation: snapshot still current (no intervening writes)
    forall (obj, ver) in read_versions:
      version_map[obj] == ver
    // Ordering: conflicting predecessors committed
    forall k in conflict_deps(task_id):
      dep_status[k] == Resolved
    // Structural: successor slots exist
    forall k in successor_keys:
      dep_status[k] exists
  ensures
    task_id in committed_tasks
    forall k in successor_keys:
      dep_status[k] == Resolved
```

Both encode the same fundamental property: **a task may only produce
effects when its ordering constraints are satisfied**. The difference
is *what* the constraint checks—explicit dependency resolution
(pessimistic) or snapshot validity plus conflict ordering
(optimistic)—but the contract shape is identical: assert ordering in
the precondition, resolve successors in the postcondition.

## 4. The Inductive Proof Chain

The exec-boundary encoding induces a natural inductive argument. Each
operation's postcondition establishes the precondition of subsequent
operations:

```
Task T1: execute_and_resolve(T1, successor_keys={k1})
  pre:  ready(T1)                        // T1 has no deps, trivially ready
  post: dep_status[k1] == Resolved

     ... runtime resolves T2's deps (k1 is now Resolved) ...

Task T2: execute_and_resolve(T2, successor_keys={k2})
  pre:  ready(T2)                        // dep_status[k1] == Resolved
  post: dep_status[k2] == Resolved       <-- from T1's postcondition

     ... runtime resolves T3's deps (k2 is now Resolved) ...

Task T3: execute_and_resolve(T3, successor_keys={k3})
  pre:  ready(T3)                        // dep_status[k2] == Resolved
  post: dep_status[k3] == Resolved       <-- from T2's postcondition
```

No matter how T1, T2, T3 are scheduled at runtime, the Hoare-triple
chain guarantees that each task's precondition is met when it reaches
the exec boundary. The proof is sequential—each step follows from
the previous postcondition—despite the execution being concurrent.

This is possible because the precondition captures an *irrevocable*
fact: once a key is `Resolved`, it remains so (monotonicity). The
ghost state grows monotonically, ensuring that a discharged
precondition cannot be invalidated by a concurrent step. The runtime
resolution mechanism (await, validation, re-execution) need not be
verified—it only needs to delay execution until the precondition
holds, which the ghost state already guarantees will eventually
happen.

## 5. A Three-Layer Architecture

We decompose the verification into three layers, each independently
reusable:

### Layer 1: Protocol State Machine

A tokenized state machine defining the synchronization points and
their transitions. This layer is parameterized over the
domain-specific key type and is agnostic to what objects or versions
mean.

The core of the state machine is one transition—the exec-boundary
transition—which is the only transition that the ordering invariant
depends on. Setup transitions (dependency registration, key
allocation) are strategy-specific extensions.

```
state_machine Protocol {
  fields {
    dep_status:        Map<Key, {Pending, Resolved}>
    task_deps:         Map<TaskId, Set<Key>>
    completed_tasks:   Set<TaskId>
  }

  // The exec-boundary transition (universal)
  transition execute_and_resolve(task_id, successor_keys) {
    require task_deps.contains(task_id)
    require forall k in task_deps[task_id]:
      dep_status[k] == Resolved
    require forall k in successor_keys:
      dep_status[k] exists

    update dep_status |= {k -> Resolved : k in successor_keys}
    update completed_tasks |= {task_id}
  }

  // Setup transitions (strategy-specific, e.g. pessimistic)
  transition register_deps(task_id, deps) {
    require !task_deps.contains(task_id)
    require forall k in deps: dep_status[k] exists
    update task_deps[task_id] = deps
  }

  transition allocate_key(key) {
    require !dep_status.contains(key)
    update dep_status[key] = Pending
  }
}
```

The protocol carries one invariant:

> **Ordering Preserved:** For every completed task, all its
> predecessor keys were `Resolved` at completion time.

Only the exec-boundary transition can add tasks to `completed_tasks`,
and its precondition requires exactly this property for the
completing task. A standalone lemma establishes preservation:

```
lemma execute_preserves_ordering(s, task_id, successor_keys)
  requires
    s.ordering_preserved()
    s.can_execute(task_id, successor_keys)
  ensures
    s.execute_and_resolve(task_id, successor_keys).ordering_preserved()
```

The proof handles two cases: for the newly completed task, ordering
holds by the precondition; for all previously completed tasks,
ordering is preserved because `Resolved` keys remain `Resolved`
under the union (monotonicity). The setup transitions
(`register_deps`, `allocate_key`) do not touch `completed_tasks`
and therefore preserve the invariant trivially.

### Layer 2: Hoare-Triple API

A wrapper that composes protocol transitions into caller-facing
operations with explicit pre/postconditions. The primary contract is
the exec-boundary operation:

```
struct VerifiedExec {
  // ghost tokens witnessing protocol state
  inst:           Protocol::Instance
  dep_status_tok: Protocol::dep_status
  task_deps_tok:  Protocol::task_deps
  completed_tok:  Protocol::completed_tasks
}

impl VerifiedExec {
  // Readiness predicate: all predecessors resolved
  spec fn ready(self, task_id) -> bool {
    self.task_deps_tok[task_id] exists
    && forall k in self.task_deps_tok[task_id]:
         self.dep_status_tok[k] == Resolved
  }

  // THE exec-boundary contract
  fn execute_and_resolve(&mut self, task_id, successor_keys)
    requires
      old(self).ready(task_id)                  // deps are Resolved
      forall k in successor_keys:
        old(self).dep_status_tok[k] exists
    ensures
      self.completed_tok.contains(task_id)
      forall k in successor_keys:
        self.dep_status_tok[k] == Resolved
}
```

This is the universal contract. Strategy-specific setup operations
(dependency registration, speculative execution, etc.) may precede
it, but they are not part of the core proof obligation. Each
strategy composes the exec-boundary contract with its own runtime
resolution mechanism:

**Pessimistic composition** — register, await, then exec:

```
  fn pessimistic_lifecycle(&mut self, task_id, deps, successor_keys, body)
  {
    ghost { self.register_deps(task_id, deps); }       // setup

    runtime { self.await_deps(task_id); }               // runtime resolution
    // --- exec boundary: self.ready(task_id) holds ---
    body.run();
    ghost { self.execute_and_resolve(task_id, successor_keys); }
  }
```

**Optimistic composition** — speculate, validate, then commit:

```
  fn optimistic_lifecycle(&mut self, task_id, successor_keys, body)
  {
    let snapshot = self.take_snapshot();                 // setup
    let result = body.run_speculative(snapshot);

    runtime { self.validate(snapshot); }                 // runtime resolution
    // --- exec boundary: snapshot still valid ---
    ghost { self.commit_and_resolve(task_id, successor_keys); }
  }
```

In both cases, the runtime resolution phase (await, validation) is
outside the verification boundary. The ghost-level proof does not
depend on the runtime mechanism being correct—it depends only on the
exec-boundary precondition being met when `execute_and_resolve` (or
`commit_and_resolve`) is called. The runtime mechanism is a
performance or speculation concern, not a correctness concern.

### Layer 3: Refinement Theorem

An abstraction function maps the protocol state to a sequential
reference model, and a lifting lemma shows that per-object properties
compose to global refinement.

```
spec fn abstraction(protocol_state) -> SequentialState {
  SequentialState {
    object_versions: committed_versions(protocol_state)
    executed_tasks:  protocol_state.completed_tasks
  }
}

// Sequential reference: fold transactions in log order
spec fn sequential_execution(log: Seq<Transaction>) -> SequentialState

// THE theorem
lemma refinement(protocol_state, log)
  requires
    log_well_formed(log)
    ordering_preserved(protocol_state)
    completed_tasks == log_task_ids(log)
    per_object_properties_hold(protocol_state, log)
  ensures
    abstraction(protocol_state) == sequential_execution(log)
```

## 6. Applicability Across Execution Strategies

The precondition technique is not specific to any single execution
strategy. In all cases, the exec-boundary precondition asserts that
ordering constraints are met; the strategies differ only in *how* and
*when* the runtime establishes this precondition.

**Pessimistic (register -> await -> execute -> resolve).** The
runtime resolution is an explicit await on predecessor tasks. At the
exec boundary, all predecessor keys are `Resolved` because the await
blocked until they were. The spawn-boundary registration happens
before the await.

```
    spawn boundary             exec boundary
         |                          |
  register_deps(T)    .await    execute_and_resolve(T)
         |               |          |
   deps: Pending    deps: ???    deps: Resolved
```

**Optimistic (execute -> validate -> commit/resolve).** Tasks execute
speculatively on a snapshot. The runtime resolution is snapshot
validation: checking that no conflicting write has been committed
since the snapshot was taken. The exec boundary is the commit point.

```
    spawn boundary                     exec boundary
         |                                  |
   begin_speculative(T)   validate    commit_and_resolve(T)
         |                   |               |
   snapshot taken     read-set valid?   versions match
```

The commit API's precondition encodes the validation result:

```
fn commit_and_resolve(task_id, read_versions, successor_keys)
  requires
    // Validation: snapshot still current
    forall (obj, ver) in read_versions:
      version_map[obj] == ver
    // Ordering: conflicting predecessors committed
    forall k in conflict_deps(task_id):
      dep_status[k] == Resolved
    // Successor slots exist
    forall k in successor_keys:
      dep_status[k] exists
  ensures
    task_id in committed_tasks
    forall k in successor_keys:
      version_map[k.obj] == new_version
      dep_status[k] == Resolved
```

The validation check (`version_map[obj] == ver`) is the optimistic
analog of the pessimistic `dep_status[k] == Resolved` check—both
assert that no intervening write has invalidated the ordering
assumption. The inductive proof chain is identical: each committed
task's postcondition establishes the precondition for the next task
in log order.

**Hybrid (execute with bounded re-execution).** Some systems execute
optimistically but re-execute on conflict rather than aborting. The
runtime resolution is re-execution until convergence. The exec
boundary is reached when the re-executed result matches the current
state:

```
fn commit_after_reexec(task_id, final_versions, successor_keys)
  requires
    // After re-execution, versions match current state
    forall (obj, ver) in final_versions:
      version_map[obj] == ver
    ...
```

In all three strategies, the proof obligation reduces to: *show that
the application-level runtime resolution mechanism (await, validation,
re-execution) establishes the exec-boundary precondition*. The
protocol layer and refinement theorem are reused as-is.

## 7. Per-Object Decomposition as a Proof Strategy

A recurring challenge in refinement proofs for concurrent systems is
the state-space explosion when relating concurrent and sequential
states. Our architecture addresses this through *per-object
decomposition*: the global refinement theorem is reduced to a
conjunction of per-object properties.

For each object independently, we establish:

> The committed version equals the version produced by the last
> completed writer in the reference log.

This property is local—it depends only on the transactions touching
that object—and can be proved by induction on the log prefix. The
lifting lemma then composes these per-object facts:

```
lemma per_object_lifting(protocol_state, log)
  requires
    log_well_formed(log)
    ordering_preserved(protocol_state)
    forall obj:
      committed_version(protocol_state, obj)
        == last_writer_version(log, obj)
  ensures
    abstraction(protocol_state) == sequential_execution(log)
```

The proof is structurally simple: both sides agree on
`get_version(obj)` for every object (by the per-object hypothesis),
and they agree on `executed_tasks` (by the completeness assumption).
Extensional equality of the state follows.

This decomposition is a direct consequence of the deterministic
execution model: tasks affect objects through versioned writes, and
the final version of each object depends only on the subset of tasks
that write to it. No cross-object reasoning is needed.

## 8. Separation of Concerns

The three-layer architecture yields a clean separation that maps to
distinct verification efforts:

| Layer | Proves | Reusable? |
|---|---|---|
| Protocol SM | Transitions preserve ordering invariant | Yes — parameterized over key type |
| Hoare-Triple API | Each boundary operation satisfies its contract | Yes — independent of object semantics |
| Refinement Bridge | Protocol state refines sequential model | Partially — abstraction function is domain-specific |

The first two layers are fully reusable: any system that implements
the `{register; resolve; execute; resolve-successors}` pattern (in
any variant—pessimistic, optimistic, or hybrid) can instantiate the
protocol state machine and inherit the ordering preservation proof.
The refinement bridge requires defining an abstraction function from
the concrete state to the sequential model, which is domain-specific
but structurally straightforward (typically a direct field mapping).

## 9. Discussion

**Why the exec boundary, not earlier.** A natural but incorrect
approach is to place the Hoare-triple precondition at an earlier
point—e.g., requiring that all dependencies are `Resolved` before
the task is even spawned. This does not match how concurrent systems
work: at spawn time, predecessor tasks may not have finished, and
in optimistic systems execution proceeds speculatively without
waiting at all. The exec boundary is the earliest point at which the
system *must* have established ordering constraints, and it is the
latest point at which the proof can intervene before side effects are
produced. This makes it the correct—and only—place for the
precondition.

**Comparison with linearizability.** Linearizability proofs require
identifying a linearization point for each operation within its
concurrent execution window. Our approach avoids this entirely: the
precondition asserts ordering at the exec boundary, and the protocol
guarantees that this assertion is consistent with the reference total
order. The linearization point is, in effect, the exec-boundary
call itself.

**Monotonicity as the enabling property.** The technique relies on
monotonicity of the ghost state: once a key is `Resolved`, it
remains so; once a version is committed, it is not reverted. This
ensures that a precondition proved at one point in time remains valid
at all future points. Systems with non-monotonic state (e.g.,
rollback-based concurrency control) would require additional
machinery to handle precondition invalidation.

**Trusted boundary.** The runtime resolution mechanism (await
channels, condition variables, optimistic validation, lock-based
scheduling) is outside the verification boundary. This is deliberate:
the ghost-level proof does not depend on the runtime mechanism being
correct—it depends only on the exec-boundary preconditions being met
when `execute_and_resolve` is called. The runtime mechanism is a
performance optimization (avoiding busy-waiting) or a speculation
strategy (optimistic execution), not a correctness requirement. This
separation keeps the trusted computing base minimal: only the
protocol transitions and the exec-boundary contracts are verified.
