# Section 4: System Design and Implementation

Concurrent verification requires a clear model of the system being verified. This section describes the transaction interface, the dependency controller, and the core task execution pattern that our verification targets. Unlike simple key-value stores where operations are atomic by default, the VDC (Versioned Dependency Controller) manages complex dependencies to enforce a strict semantic order on top of concurrent execution.

## 4.1 Transaction Interface

The system is verifying a scheduler for deterministic transactions. A transaction is modeled in `sequential_model.rs` as a unit of work that reads a set of objects and writes new versions to them.

```rust
pub struct Transaction {
    /// Unique identifier for this transaction's task
    pub task_id: TaskId,
    /// Objects accessed with their input versions
    pub obj_versions: Seq<(ObjId, SeqNum)>,
    /// The next version assigned to all objects (computed from max input + 1)
    pub next_version: SeqNum,
}
```

This structural definition captures the essence of a "stateful transaction": it inputs specific versions of objects and produces a single new version for all of them. This models the behavior of systems like Sui or other deterministic databases where a transaction's effects are determined by its input state.

## 4.2 The Versioned Dependency Controller (VDC)

The core component under verification is the VDC, implemented in `get_prior_deps.rs`. Its role is to hand out "tickets" (capabilities) that grant permission to execute. When a task arrives, the VDC:

1. **Calculates the Next Version**: It finds the maximum version among the transaction's input objects and increments it to determine the output version.
1. **Identifies Prior Dependencies**: It consults its internal map to find the task IDs responsible for the *input versions* of the objects. These are the "prior writers" that must complete before the current task can execute.
1. **Updates State**: It registers the current task as the writer for the *new version*, ensuring that any future task depending on this version will wait for the current task.

The VDC's map, `obj_task_map`, is a linearizable concurrent map storing `(ObjId, SeqNum) -> TaskId`. This map forms the backbone of the dependency tracking, linking object versions to the tasks that produce them.

## 4.3 Task Execution Pattern

The system verifies a specific usage pattern of the VDC, detailed in `task_ordering.rs`. This pattern ensures that tasks respect the dependencies handed out by the VDC. The lifecycle of a verified task is:

1. **Spawn**: The task registers with the VDC.
1. **Get Dependencies (`get_prior_deps`)**: The task calls the VDC to get handles for its prior dependencies and to reserve its spot as the next writer.
1. **Await**: The task waits for all `prior_handles` to become signaled. This is where the actual ordering enforcement happens.
1. **Execute**: Once dependencies are satisfied, the task executes its business logic (abstracted in the proof).
1. **Complete & Notify**: Upon completion, the task signals its own `current_handles`, waking up any successors that were waiting on it.

This pattern transforms the abstract "log order" into a concrete set of point-to-point synchronizations. The verification challenge is to prove that if every task follows this local, peer-to-peer protocol, the global execution history is indistinguishable from the sequential log.

# Section 5: Verification Approach

Verifying the correctness of a concurrent scheduler requires proving that its interleaved executions are indistinguishable from a sequential reference model. For the Versioned Dependency Controller (VDC), the target property is *final-state determinism*: ensuring that any concurrent execution of a set of transactions yields the same final state as executing the semantic log sequentially. Figure 1 illustrates the difference between traditional step-by-step refinement and our final-state approach. While step-by-step refinement requires mapping every concurrent transition to a sequential one, our approach leverages *local ordering invariants*—specifically, per-object version monotonicity—to prove global equivalence once execution completes.

## 5.1 Abstraction and System Model

The verification target is the `sequential_execution` function, which serves as the ground truth. It models the system as a map of object versions found by applying transactions one-by-one from the log.
To bridge the gap between the concurrent implementation and this reference model, we construct an *abstraction function* satisfying the simulation relation.

### Definition (Abstraction)

The abstraction function $\\alpha(S\_{conc}) \\to S\_{seq}$ maps a concurrent state $S\_{conc}$ (consisting of the dependency controller and task states) to a sequential state $S\_{seq}$.
Formally, in `refinement.rs`, we define:

```rust
spec fn abstraction(dep: DependencyController, tasks: TaskState) -> ExecutionState {
    ExecutionState {
        object_versions: compute_committed_versions(dep.map, tasks.completed),
        executed_tasks: tasks.completed,
    }
}
```

Here, `compute_committed_versions` determines the version of each object by finding the *latest* task in the log that has completed and written to that object. This definition allows us to reason about the "effective" sequential state even in the middle of concurrent execution.

## 5.2 Local-to-Global Lifting

A key contribution of this verification effort is the *lifting methodology*, which allows us to verify global determinism using only local, per-object reasoning. Instead of reasoning about the global interference of all threads, we prove that for each individual object, the version history respects the log order.

### Lemma (Per-Object Consistency)

The core invariant, `per_object_committed_version_matches`, asserts that for any object $o$, the version visible in the concurrent system matches the version that *should* be visible according to the sequential prefix of completed tasks.
$$ \\forall o \\in Objects, \\alpha(S\_{conc}).version(o) == S\_{seq}(completed_tasks).version(o) $$

This invariant is maintained by the **Next-Writer Capability** mechanism, which ensures that only the task assigned by the deterministic log can write the next version of an object. A task can only update an object's version if it holds the unique capability for that specific version step, and these capabilities are distributed strictly according to the log order.

### Theorem 1 (Simulation Transfer / Lifting)

We formalize the connection between local consistency and global refinement in `lemma_per_object_properties_lift_to_refinement`. This theorem states that if every object individually satisfies the local ordering invariant, then the global state is extensionally equal to the sequential reference execution.
$$ (\\forall o, LocalInvariant(o)) \\implies \\alpha(S\_{conc}) \\equiv S\_{seq}(Log) $$

## 5.3 Determinism Theorem

Using the simulation transfer result, we prove the main correctness theorem of the system: **Deterministic Execution Refinement**.
This theorem guarantees that provided the concurrent scheduler respects dependencies (enforced by the VDC), the final state after all tasks complete is identical to the sequential execution of the semantic log.

### Theorem 2 (Final-State Determinism)

Let $L$ be a well-formed semantic log and $T$ be the set of tasks completing $L$.
$$ \\forall \\text{exc} \\in \\text{ConcurrentExecutions}(L), \\alpha(\\text{final_state}(\\text{exc})) = \\text{sequential_execution}(L) $$

In Verus, this is captured by `theorem_deterministic_execution` in `lifting.rs`, which shows that `abstraction(dep_controller, task_state) == sequential_execution(log)` when `full_execution_complete` holds. By proving this, we demonstrate that the VDC achieves "determinism-by-construction"—the concurrency control mechanism physically prevents any divergence from the intended semantic order.
