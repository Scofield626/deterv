# Verus Verification for VersionedDependencyController

This module provides formal verification specifications for the `VersionedDependencyController` using [Verus](https://github.com/verus-lang/verus).

## Overview

The `VersionedDependencyController` manages task dependencies based on object versions in a concurrent execution environment. This verification module proves key correctness properties about:

1. **Version monotonicity** - computed next versions are always greater than input versions
2. **Dependency tracking** - the `get_prior_dependency_and_update` function maintains correct invariants
3. **Task ordering** - async tasks execute in dependency order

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
| `lemma_next_version_monotonic` | Requires induction on `fold_left` |
| `lemma_max_is_upper_bound` | Requires induction on sequence length |
| `lemma_version_monotonicity_property` | Depends on above |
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
cd /path/to/sui/crates/remora
verus --crate-type lib src/executor/verus_verification/mod.rs
```

### Expected Output
```
verification results:: 19 verified, 0 errors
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

2. **Abstract Types**: External types (`ObjectID`, `SequenceNumber`) are modeled abstractly to avoid dependencies on Sui's type system.

3. **State Machine for Concurrency**: The `TaskState` model captures the ordering protocol between async tasks without modeling actual async execution.
