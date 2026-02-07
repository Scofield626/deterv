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

## 2. Key Insight: Encoding Ordering as API Preconditions

The central insight is that **the ordering invariant needed for
determinism can be encoded entirely as preconditions and
postconditions on the execution API**, eliminating the need to reason
about concurrent schedules.

Consider a system where tasks produce side effects on shared objects.
Determinism requires that for any two tasks T1 < T2 (in the
reference total order) that conflict on an object, T1's effects are
visible before T2 executes (pessimistic) or validated before T2
commits (optimistic). Rather than proving this as a property of a
scheduler or validation protocol, we state it as a *precondition* on
the API boundary:

```
// Pessimistic: schedule-then-execute
fn schedule(task_id, deps, next_keys, body)
  requires
    forall k in deps:
      notify_state[k] == Signaled        // predecessors completed
    forall k in next_keys:
      notify_state[k] exists              // successor slots allocated
  ensures
    task_id in completed_tasks
    forall k in next_keys:
      notify_state[k] == Signaled         // successors unblocked

// Optimistic: execute-then-validate-commit
fn commit(task_id, read_set, write_set, next_keys)
  requires
    forall k in read_set:
      version_map[k] == snapshot_version[k]  // no intervening writes
    forall k in next_keys:
      version_map[k] exists
  ensures
    task_id in committed_tasks
    forall k in next_keys:
      version_map[k] == new_version          // successors observe update
```

Both APIs encode the same fundamental property: **a task may only
produce effects when its ordering constraints are satisfied**. The
difference is *when* the check occurs—before execution
(pessimistic) or before commit (optimistic)—but the precondition
shape is identical.

## 3. The Inductive Proof Chain

This encoding induces a natural inductive argument. Each operation's
postcondition establishes the precondition of subsequent operations:

```
Task T1: schedule(T1, deps={}, next_keys={k1})
  post: notify_state[k1] == Signaled

Task T2: schedule(T2, deps={k1}, next_keys={k2})
  pre:  notify_state[k1] == Signaled    <-- from T1's postcondition
  post: notify_state[k2] == Signaled

Task T3: schedule(T3, deps={k2}, next_keys={k3})
  pre:  notify_state[k2] == Signaled    <-- from T2's postcondition
  ...
```

No matter how T1, T2, T3 are scheduled at runtime, the Hoare-triple
chain guarantees that each task's precondition is met when it
executes. The proof is sequential—each step follows from the previous
postcondition—despite the execution being concurrent.

This is possible because the precondition captures an *irrevocable*
fact: once a key is `Signaled`, it remains so (monotonicity). The
ghost state (notify map, version map) grows monotonically, ensuring
that a discharged precondition cannot be invalidated by a concurrent
step.

## 4. A Three-Layer Architecture

We decompose the verification into three layers, each independently
reusable:

### Layer 1: Protocol State Machine

A tokenized state machine defining the synchronization points and
their transitions. This layer is parameterized over the
domain-specific key type and is agnostic to what objects or versions
mean.

```
state_machine Protocol {
  fields {
    signal_state:      Map<Key, {Pending, Signaled}>
    task_deps:         Map<TaskId, Set<Key>>
    completed_tasks:   Set<TaskId>
  }

  transition register_deps(task_id, deps) {
    require !task_deps.contains(task_id)
    require forall k in deps: signal_state[k] exists
    update task_deps[task_id] = deps
  }

  transition complete_and_signal(task_id, next_keys) {
    require task_deps.contains(task_id)
    require forall k in task_deps[task_id]:
      signal_state[k] == Signaled
    require forall k in next_keys:
      signal_state[k] exists

    update signal_state |= {k -> Signaled : k in next_keys}
    update completed_tasks |= {task_id}
  }
}
```

The protocol carries one invariant:

> **Ordering Preserved:** For every completed task, all its
> predecessor keys were `Signaled` at completion time.

This is preserved inductively by `complete_and_signal`, whose
precondition requires exactly this property for the completing task.
A standalone lemma establishes preservation:

```
lemma complete_preserves_ordering(s, task_id, next_keys)
  requires
    s.ordering_preserved()
    s.can_complete(task_id, next_keys)
  ensures
    s.complete_and_signal(task_id, next_keys).ordering_preserved()
```

### Layer 2: Hoare-Triple API

A wrapper that composes protocol transitions into caller-facing
operations with explicit pre/postconditions. The API encapsulates the
internal transition sequence and exposes only the contract:

```
struct VerifiedExec {
  // ghost tokens witnessing protocol state
  inst:           Protocol::Instance
  signal_tok:     Protocol::signal_state
  task_deps_tok:  Protocol::task_deps
  completed_tok:  Protocol::completed_tasks
}

impl VerifiedExec {
  spec fn ready(self, task_id) -> bool {
    self.task_deps_tok[task_id] exists
    && forall k in self.task_deps_tok[task_id]:
         self.signal_tok[k] == Signaled
  }

  fn schedule(&mut self, task_id, deps, next_keys, body)
    requires
      !old(self).task_deps_tok.contains(task_id)
      forall k in deps: old(self).signal_tok[k] == Signaled
      forall k in next_keys: old(self).signal_tok[k] exists
    ensures
      self.completed_tok.contains(task_id)
      forall k in next_keys: self.signal_tok[k] == Signaled
  {
    ghost { self.register_deps(task_id, deps); }
    runtime { self.await(deps); }           // runtime synchronization
    body.run();                             // business logic
    ghost { self.complete_and_signal(task_id, next_keys); }
  }
}
```

The runtime `await` call is present for executable correctness but
is *transparent* to the proof: the precondition already asserts that
all deps are `Signaled`, so the await is a no-op at the ghost level.
This cleanly separates the verification argument (ghost state +
preconditions) from the runtime synchronization mechanism (notify
channels, condition variables, futures).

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

## 5. Applicability Beyond Pessimistic Execution

The precondition technique is not specific to the pessimistic
schedule-then-execute pattern. We identify three classes of
deterministic execution where the same structure applies:

**Pessimistic (schedule -> execute -> signal).** The `schedule` API
requires predecessor keys to be `Signaled` before execution begins.
The dependency graph is known statically. This is the pattern used
in dependency-gated state machine replication.

**Optimistic (execute -> validate -> commit).** Tasks execute
speculatively on a snapshot, then validate that no conflicting write
has committed since the snapshot was taken. The precondition shifts
to the `commit` API:

```
fn commit(task_id, read_versions, write_keys, next_keys)
  requires
    // Validation: snapshot still current
    forall (obj, ver) in read_versions:
      version_map[obj] == ver
    // Ordering: conflicting predecessors committed
    forall k in conflict_keys(task_id):
      signal_state[k] == Signaled
    // Successor slots exist
    forall k in next_keys:
      signal_state[k] exists
  ensures
    task_id in committed_tasks
    forall k in next_keys:
      version_map[k.obj] == new_version
      signal_state[k] == Signaled
```

The validation check (`version_map[obj] == ver`) is analogous to the
pessimistic predecessor check—both assert that no intervening write
has invalidated the ordering assumption. The proof chain is identical:
each committed task's postcondition establishes the precondition for
the next task in log order.

**Hybrid (execute with bounded re-execution).** Some systems execute
optimistically but re-execute on conflict rather than aborting. The
`commit` precondition additionally encodes the version match after
re-execution, and the postcondition ensures convergence:

```
fn commit_after_reexec(task_id, final_versions, write_keys, next_keys)
  requires
    // After re-execution, versions match current state
    forall (obj, ver) in final_versions:
      version_map[obj] == ver
    ...
```

In all three cases, the proof obligation reduces to: *show that
the application-level registration/validation/re-execution logic
establishes the precondition*. The protocol layer and refinement
theorem are reused as-is.

## 6. Per-Object Decomposition as a Proof Strategy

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

## 7. Separation of Concerns

The three-layer architecture yields a clean separation that maps to
distinct verification efforts:

| Layer | Proves | Reusable? |
|---|---|---|
| Protocol SM | Transitions preserve ordering invariant | Yes — parameterized over key type |
| Hoare-Triple API | Each operation satisfies its contract | Yes — independent of object semantics |
| Refinement Bridge | Protocol state refines sequential model | Partially — abstraction function is domain-specific |

The first two layers are fully reusable: any system that implements
the `{gate; execute; signal}` pattern (in any variant—pessimistic,
optimistic, or hybrid) can instantiate the protocol state machine
and inherit the ordering preservation proof. The refinement bridge
requires defining an abstraction function from the concrete state to
the sequential model, which is domain-specific but structurally
straightforward (typically a direct field mapping).

## 8. Discussion

**Comparison with linearizability.** Linearizability proofs require
identifying a linearization point for each operation within its
concurrent execution window. Our approach avoids this entirely: the
precondition asserts ordering at the API boundary, and the protocol
guarantees that this assertion is consistent with the reference total
order. The linearization point is, in effect, the API call itself.

**Monotonicity as the enabling property.** The technique relies on
monotonicity of the ghost state: once a key is `Signaled`, it
remains so; once a version is committed, it is not reverted. This
ensures that a precondition proved at one point in time remains valid
at all future points. Systems with non-monotonic state (e.g.,
rollback-based concurrency control) would require additional
machinery to handle precondition invalidation.

**Trusted boundary.** The runtime synchronization mechanism (await
channels, condition variables, lock-based scheduling) is outside the
verification boundary. This is deliberate: the ghost-level proof
does not depend on runtime synchronization being correct—it depends
only on the preconditions being met. The runtime mechanism is a
performance optimization (avoiding busy-waiting), not a correctness
requirement. This separation keeps the trusted computing base
minimal.
