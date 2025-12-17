# Formal Verification Documentation

## Overview

This document describes the formal verification approach for the Versioned Dependency Controller (VDC). The implementation includes specifications that could be verified using the Verus verification framework.

## Verification Goals

The primary goal is to prove that the VDC correctly manages inter-task dependencies without introducing race conditions, deadlocks, or correctness issues.

## Key Properties to Verify

### 1. Safety Properties

#### Version Monotonicity
**Property**: The `calculate_next_version` function always returns a value strictly greater than all input versions.

**Specification**:
```rust
// requires: !obj_versions.is_empty()
// ensures: forall i in 0..obj_versions.len(): result > obj_versions[i].1
```

**Proof Strategy**: 
- Show that `max(versions) >= all versions` by definition
- Show that `max(versions) + 1 > all versions`

#### Invariant Preservation
**Property**: All operations preserve the initial_version invariant.

**Specification**:
```rust
// inv_initial_version: self.initial_version == 2
// Operations that must preserve this:
// - get_prior_dependency_and_update
// - remove_dependency
```

**Proof Strategy**:
- Show that no operation modifies `initial_version`
- Use induction on operation sequences

### 2. Correctness Properties

#### Dependency Ordering
**Property**: If task T2 depends on task T1 (same object, higher version), then T2's prior handle matches T1's next handle.

**Specification**:
```rust
// If T1 accesses (obj, v) and creates next_handle for (obj, v+1)
// Then T2 accessing (obj, v+1) gets prior_handle == next_handle
```

**Proof Strategy**:
- Show that `entry_helper` returns existing handles when present
- Show that version calculation ensures proper sequencing

#### Selective Dependency Tracking
**Property**: The `ignore_prior` and `ignore_next` flags correctly control which dependencies are tracked.

**Specification**:
```rust
// ignore_prior == true => prior_handles.is_empty()
// ignore_next == true => next_handles.is_empty()
// both true => no entries created in map (unless by other calls)
```

**Verification**: Covered by tests `test_ignore_prior_flag`, `test_ignore_next_flag`, `test_both_flags_true`

### 3. Liveness Properties

#### Deadlock Freedom
**Property**: The dependency graph is acyclic, preventing deadlocks.

**Proof Strategy**:
- Show that version numbers strictly increase
- Tasks only depend on strictly lower versions
- Therefore, no cycles can form

**Key Insight**: Since `next_v = max(versions) + 1`, and tasks wait on their input versions but create handles for next_v, dependencies always point "backward" in version order.

## Verification Approach with Verus

### Data Structure Specifications

The VDC uses a map from `(ObjectID, SequenceNumber)` to optional task handles:

```rust
pub struct VersionedDependencyController {
    obj_task_map: Map<(ObjectID, SequenceNumber), TaskEntry>,
    initial_version: SequenceNumber,
}
```

**Map Invariants**:
- Keys are unique `(ObjectID, SequenceNumber)` pairs
- Values are `Some(TaskHandle)` (never `None` after insertion)
- The map can grow but entries can be removed

### Function Contracts

#### `new()`
```rust
ensures: 
  result.initial_version == 2 &&
  result.obj_task_map.is_empty()
```

#### `has_task_for_object(obj_id, seq_num)`
```rust
ensures:
  result == self.obj_task_map.contains_key((obj_id, seq_num))
```

#### `calculate_next_version(obj_versions)`
```rust
requires:
  !obj_versions.is_empty()
ensures:
  result == max({v | (_, v) in obj_versions}) + 1 &&
  forall i in 0..obj_versions.len(): result > obj_versions[i].1
```

#### `get_prior_dependency_and_update(task_id, obj_versions, ignore_prior, ignore_next)`
```rust
requires:
  !obj_versions.is_empty()
ensures:
  // Next version calculation
  let next_v = calculate_next_version(obj_versions);
  
  // Prior handles
  forall (obj_id, seq_num) in obj_versions:
    if seq_num > self.initial_version && !ignore_prior:
      exists h in result.0: h corresponds to (obj_id, seq_num)
  
  // Next handles  
  forall (obj_id, _) in obj_versions:
    if !ignore_next:
      exists h in result.1: h corresponds to (obj_id, next_v)
  
  // Invariant preservation
  result.initial_version == self.initial_version
```

#### `remove_dependency(obj_versions)`
```rust
ensures:
  forall (obj_id, seq_num) in obj_versions:
    !self.obj_task_map.contains_key((obj_id, seq_num))
  &&
  self.initial_version unchanged
```

## Proof Obligations

### Lemma 1: Maximum is Greater Than All Elements
```rust
lemma max_is_maximum(versions: Seq<u64>, i: int)
  requires: versions.len() > 0, 0 <= i < versions.len()
  ensures: max(versions) >= versions[i]
```

**Proof**: By induction on the sequence length and definition of max.

### Lemma 2: Next Version is Greater
```rust
lemma next_version_greater(obj_versions: Seq<(ObjectID, SequenceNumber)>, i: int)
  requires: obj_versions.len() > 0, 0 <= i < obj_versions.len()
  ensures: calculate_next_version(obj_versions) > obj_versions[i].1
```

**Proof**: Uses Lemma 1 and the fact that `next = max + 1 > max >= all elements`.

### Lemma 3: Invariant Preservation
```rust
lemma operations_preserve_initial_version(vdc: VDC, op: Operation)
  requires: vdc.inv_initial_version()
  ensures: op(vdc).inv_initial_version()
```

**Proof**: Case analysis on operations; none modify `initial_version` field.

## Test-Based Validation

While full formal verification requires tools like Verus, we validate key properties through comprehensive testing:

1. **Unit Tests**: Verify individual operations work correctly
2. **Property Tests**: Check invariants hold across operation sequences
3. **Edge Case Tests**: Validate boundary conditions (initial_version, empty maps, etc.)

### Test Categories

#### Basic Functionality Tests
- `test_new_controller`: Validates initial state
- `test_calculate_next_version`: Checks version calculation

#### Dependency Tracking Tests  
- `test_no_prior_dependencies`: First access to objects
- `test_with_prior_dependencies_same_object_different_versions`: Sequential access
- `test_partial_prior_dependencies_with_versions`: Multiple objects

#### Control Flow Tests
- `test_ignore_prior_flag`: Validates selective dependency tracking
- `test_ignore_next_flag`: Validates forward dependency control
- `test_both_flags_true`: Edge case with both flags

#### Cleanup Tests
- `test_remove_dependency`: Single dependency removal
- `test_remove_multiple_dependencies`: Bulk cleanup

#### Edge Case Tests
- `test_initial_version_behavior`: Boundary at initial_version

## Future Work

### Full Verus Integration

To enable full formal verification with Verus:

1. Install Verus toolchain
2. Add Verus dependencies to Cargo.toml with local paths
3. Convert comment-based specifications to actual Verus annotations
4. Add proof functions for lemmas
5. Run Verus verification to check all proofs

### Additional Properties

Properties that could be verified with more complex specifications:

1. **Concurrent Correctness**: Using separation logic to prove thread-safety
2. **Progress Guarantees**: Prove that waiting tasks eventually proceed
3. **Memory Safety**: Prove no dangling references to task handles
4. **Fairness**: Prove that no task is indefinitely starved

### Performance Verification

Properties about algorithmic complexity:

1. **Time Complexity**: O(n) for n objects in get_prior_dependency_and_update
2. **Space Complexity**: O(tasks × objects) for the dependency map
3. **Contention Analysis**: Prove bounded lock contention on the concurrent map

## References

- Verus: https://github.com/verus-lang/verus
- Original VDC Implementation: https://github.com/Scofield626/sui/blob/simple-checkpoint/crates/remora/src/executor/versioned_dependency_controller.rs
- DashMap Documentation: https://docs.rs/dashmap/
