# Verus Verification for VersionedDependencyController

This module provides formal verification specifications for the `VersionedDependencyController`
using [Verus](https://github.com/verus-lang/verus).

## Overview

The `VersionedDependencyController` manages task dependencies based on object versions in a concurrent
execution environment. This verification module proves key correctness properties about:

1. **Version monotonicity** - computed next versions are always greater than input versions
1. **Dependency tracking** - the `get_prior_dependency_and_update` function maintains correct invariants
1. **Task ordering** - async tasks execute in dependency order
1. **Refinement** - concurrent execution refines to sequential log order under stated assumptions

## Files

| File | Description |
|------|-------------|
| `mod.rs` | Module entry point with Verus imports |
| `types.rs` | Abstract type definitions (`ObjId`, `SeqNum`, `NotifyState`) |
| `concurrent_map.rs` | Pure specification model for concurrent HashMap |
| `get_prior_deps.rs` | Specifications and proofs for `get_prior_dependency_and_update` |
| `task_ordering.rs` | State machine model for async task ordering |
| `sequential_model.rs` | Sequential reference model for refinement |
| `next_writer.rs` | Next-writer capability abstraction |
| `refinement.rs` | Forward-simulation refinement proof |
| `lifting.rs` | Global lifting lemma + determinism theorem |

## Properties Verified

### Version Monotonicity

```rust
/// next_version is strictly greater than all input versions
pub proof fn lemma_next_version_monotonic(versions: Seq<(ObjId, SeqNum)>)
    ensures forall|i: int| 0 <= i < versions.len() ==>
        next_version_spec(versions).value > versions[i].1.value
```

### get_prior_dependency_and_update Postconditions

- Prior keys reference existing entries with version > initial_version
- Next version entries are created for all input objects
- `ignore_prior` flag → no prior keys returned
- `ignore_next` flag → no next keys created

### Task Ordering Invariant

```rust
/// All completed tasks have their predecessors signaled
pub open spec fn ordering_preserved(self) -> bool {
    forall|task_id: TaskId| self.completed_tasks.contains(task_id) ==> {
        let prior_keys = self.task_predecessors[task_id];
        forall|k: ObjKey| prior_keys.contains(k) ==>
            self.notify_states[k] == NotifyState::Signaled
    }
}
```

### Refinement and Determinism

```rust
/// Deterministic execution refines to sequential log execution
pub proof fn theorem_deterministic_execution(
    dep_controller: DependencyControllerSpec,
    task_state: TaskState,
    log: Seq<Transaction>,
) -> ...
```

## Admitted Proofs

All proof bodies are mechanized; there are no remaining `assume` statements in the Rust proofs.

## Running Verification

### Prerequisites

Install Verus from [releases](https://github.com/verus-lang/verus/releases):

```bash
wget https://github.com/verus-lang/verus/releases/latest/download/verus-x86_64-linux.zip
unzip verus-x86_64-linux.zip
```

### Run

```bash
cd /path/to/verified-vdc
verus --crate-type lib mod.rs
```

### Expected Output

```text
verification results:: <N> verified, 0 errors
```

> As of 2026-02-04: `verification results:: 85 verified, 0 errors` (exact count depends on Verus version
> and proof inlining).

## Mapping to Original Code

| Specification | Original Code |
|--------------|---------------|
| `ObjId` | `sui_types::base_types::ObjectID` |
| `SeqNum` | `sui_types::base_types::SequenceNumber` |
| `ConcurrentMapSpec` | `dashmap::DashMap` |
| `DependencyControllerSpec` | `VersionedDependencyController` |
| `NotifyState` | `tokio::sync::Notify` state |
| `TaskState` | Async task execution state in `proxy/core.rs` |

## Design Decisions

1. **Pure Specification Model**: We use `spec` functions instead of executable `exec` functions to focus on proving properties without verifying the concurrent data structure implementation itself.

1. **Abstract Types**: External types (`ObjectID`, `SequenceNumber`) are modeled abstractly to avoid dependencies on Sui's type system.

1. **State Machine for Concurrency**: The `TaskState` model captures the ordering protocol between async tasks without modeling actual async execution.

1. **Overflow Alignment**: `SeqNum::next_spec` now has a `recommends` clause matching `next_exec`'s overflow precondition.

1. **Linearizability Model**: `ConcurrentMapSpec` includes documented linearization points and rely-guarantee conditions for concurrent operations.

## Verification Scope

### What Is Verified

- Sequential correctness of dependency tracking algorithm
- Version monotonicity properties (`next_version > all input versions`)
- Prior key construction (only returns existing entries with version > initial)
- Next key construction (creates entries for all objects)
- Map update correctness
- Task ordering invariant (predecessors signaled before completion)
- Entry immutability invariant for concurrent map
- Sequential reference model and log well-formedness conditions
- Abstraction from concurrent state to sequential state
- Forward-simulation refinement and global lifting lemma
- Determinism theorem (concurrent execution ≡ sequential log execution)

### What Is Not Verified (Out of Scope)

- Full concurrency interleavings beyond the specified linearizable map model
- Runtime behavior of DashMap and Tokio (assumed by specification)
- Liveness / progress properties (e.g., eventual completion)
- Non-determinism from time, randomness, or external I/O
- Implementation conformance (specification vs. concrete Rust code)

### Assumptions

1. **Linearizability**: DashMap operations are linearizable
1. **Notify Semantics**: `Notify::notify_one()` eventually signals exactly one waiter
1. **Spawn Ordering**: Tasks are spawned and call `get_prior_dependency_and_update` atomically with respect to the dependency map
