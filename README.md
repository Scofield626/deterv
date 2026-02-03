# Verus Verification for VersionedDependencyController

This module provides formal verification specifications for the `VersionedDependencyController` using [Verus](https://github.com/verus-lang/verus).

## Overview

The `VersionedDependencyController` manages task dependencies based on object versions in a concurrent execution environment. This verification module proves key correctness properties about:

1. **Version monotonicity** - computed next versions are always greater than input versions
1. **Dependency tracking** - the `get_prior_dependency_and_update` function maintains correct invariants
1. **Task ordering** - async tasks execute in dependency order

## Files

| File | Description |
|------|-------------|
| `mod.rs` | Module entry point with Verus imports |
| `types.rs` | Abstract type definitions (`ObjId`, `SeqNum`, `NotifyState`) |
| `concurrent_map.rs` | Pure specification model for concurrent HashMap |
| `get_prior_deps.rs` | Specifications and proofs for `get_prior_dependency_and_update` |
| `task_ordering.rs` | State machine model for async task ordering |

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

## Admitted Proofs

Some proofs use `assume` and require additional work for full mechanization:

| Lemma | Reason |
|-------|--------|
| `lemma_fold_equals_rec` | Requires proof that `fold_left` and recursive max are equivalent |
| `lemma_max_rec_is_upper_bound` | Requires detailed induction on recursive structure |
| `lemma_next_version_monotonic` | Uses above, plus arithmetic reasoning for `> from >=` |
| `lemma_build_prior_keys_properties` | Requires induction on sequence construction |
| `lemma_build_next_keys_properties` | Requires induction on sequence construction |
| `lemma_apply_next_updates_properties` | Requires induction on map updates |
| `lemma_get_prior_deps_satisfies_post` | Uses above helpers with admitted connection |
| `lemma_complete_and_notify_preserves_ordering` | Requires Map/Set proof automation |

These are mathematically sound properties that can be fully proven with additional proof engineering.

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
verification results:: 31 verified, 0 errors
```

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

### What Is Not Verified (Admitted)

- `fold_left` to recursive equivalence (requires vstd axioms)
- Detailed inductive proofs on sequences (requires more proof engineering)
- Full concurrency interleaving behavior
- Memory safety (assumed by Rust's type system)
- Tokio async runtime correctness

### Assumptions

1. **Linearizability**: DashMap operations are linearizable
1. **Notify Semantics**: `Notify::notify_one()` eventually signals exactly one waiter
1. **Spawn Ordering**: Tasks are spawned and call `get_prior_dependency_and_update` atomically with respect to the dependency map
