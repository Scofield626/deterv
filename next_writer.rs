// Copyright (c) Mysten Labs, Inc.
// SPDX-License-Identifier: Apache-2.0
//! Next-Writer Capability Abstraction (Phase 2)
//!
//! This module provides the key abstraction linking Phase 1 (dependency controller)
//! to Phase 2 (refinement proof).
//!
//! # Key Insight
//!
//! The dependency controller assigns "next-writer capabilities" to tasks.
//! A task with version V for object O is the unique writer for that version.
//! This uniqueness is what enables deterministic execution.
//!
//! # Properties
//!
//! - **Uniqueness**: At most one task has capability for (obj, ver)
//! - **Monotonicity**: Once assigned, capabilities never change
//! - **Connection**: Links to `get_prior_deps.rs` postconditions
use super::concurrent_map::ConcurrentMapSpec;
use super::types::*;
use vstd::map::Map;
use vstd::prelude::*;
use vstd::set::Set;

verus! {

// =============================================================================
// NEXT-WRITER CAPABILITY SPECIFICATION
// =============================================================================
/// Check if a task has next-writer capability for a specific object version.
///
/// A task has capability for (obj_id, version) if it is registered in the
/// dependency controller's map for that key.
pub open spec fn has_next_writer_capability(
    map: Map<ObjKey, TaskId>,
    task_id: TaskId,
    obj_id: ObjId,
    version: SeqNum,
) -> bool {
    let key = (obj_id, version);
    map.contains_key(key) && map[key] == task_id
}

/// Alternative: Check capability using ObjKey directly
pub open spec fn has_capability_for_key(
    map: Map<ObjKey, TaskId>,
    task_id: TaskId,
    key: ObjKey,
) -> bool {
    map.contains_key(key) && map[key] == task_id
}

/// Get the next-writer for an object at a specific version (if exists)
pub open spec fn get_next_writer(
    map: Map<ObjKey, TaskId>,
    obj_id: ObjId,
    version: SeqNum,
) -> Option<TaskId> {
    let key = (obj_id, version);
    if map.contains_key(key) {
        Some(map[key])
    } else {
        None
    }
}

// =============================================================================
// MONOTONICITY PROPERTY
// =============================================================================
/// Monotonicity invariant: Once a capability is assigned, it never changes.
///
/// This is the key property that enables reasoning about determinism:
/// if task T is assigned version V for object O, no other task can
/// ever claim that capability.
pub open spec fn next_writer_monotone(
    old_map: Map<ObjKey, TaskId>,
    new_map: Map<ObjKey, TaskId>,
) -> bool {
    forall|key: ObjKey| #[trigger]
        old_map.contains_key(key) ==> (new_map.contains_key(key) && new_map[key] == old_map[key])
}

/// Uniqueness property: Each (obj, version) maps to at most one task.
/// This follows directly from Map semantics but we make it explicit.
pub open spec fn next_writer_unique(map: Map<ObjKey, TaskId>) -> bool {
    // By definition of Map: keys are unique, so there's at most one value per key
    true
}

// =============================================================================
// CONNECTION TO get_prior_deps.rs
// =============================================================================
/// After `get_prior_dependency_and_update`, the task has capabilities for all next_keys.
///
/// This connects the Phase 1 postcondition to Phase 2 next-writer abstraction.
pub open spec fn task_acquired_next_writer_capabilities(
    new_map: Map<ObjKey, TaskId>,
    task_id: TaskId,
    next_keys: Seq<ObjKey>,
) -> bool {
    forall|i: int|
        0 <= i < next_keys.len() ==> #[trigger] has_capability_for_key(
            new_map,
            task_id,
            next_keys[i],
        )
}

/// The prior_keys reference existing capabilities (from previous tasks).
pub open spec fn prior_keys_have_existing_capabilities(
    map: Map<ObjKey, TaskId>,
    prior_keys: Seq<ObjKey>,
) -> bool {
    forall|i: int| 0 <= i < prior_keys.len() ==> #[trigger] map.contains_key(prior_keys[i])
}

// =============================================================================
// LEMMAS: NEXT-WRITER PROPERTIES
// =============================================================================
/// Lemma: Monotonicity is preserved after insert of a new key.
pub proof fn lemma_insert_preserves_monotone(
    old_map: Map<ObjKey, TaskId>,
    key: ObjKey,
    task_id: TaskId,
)
    requires
        !old_map.contains_key(key),
    ensures
        next_writer_monotone(old_map, old_map.insert(key, task_id)),
{
    // For any key k in old_map:
    //   - If k == key: contradiction (key not in old_map)
    //   - If k != key: old_map[k] == new_map[k] by insert semantics
}

/// Lemma: entry_or_insert preserves monotonicity (from ConcurrentMapSpec).
pub proof fn lemma_entry_or_insert_preserves_monotone(
    map: ConcurrentMapSpec,
    key: ObjKey,
    task_id: TaskId,
)
    ensures
        next_writer_monotone(map.contents, map.entry_or_insert(key, task_id).0.contents),
{
    let (new_map, _) = map.entry_or_insert(key, task_id);

    // Case 1: key already exists -> map unchanged
    // Case 2: key doesn't exist -> only the new key is added
    // In both cases, existing entries are preserved
}

/// Lemma: Uniqueness is trivially preserved (Map semantics).
pub proof fn lemma_uniqueness_preserved(map: Map<ObjKey, TaskId>, key: ObjKey, task_id: TaskId)
    ensures
        next_writer_unique(map.insert(key, task_id)),
{
    // Uniqueness is built into Map definition
}

/// Lemma: After acquiring capability, the task is the next-writer.
pub proof fn lemma_acquired_capability_is_next_writer(
    map: Map<ObjKey, TaskId>,
    task_id: TaskId,
    key: ObjKey,
)
    requires
        has_capability_for_key(map, task_id, key),
    ensures
        get_next_writer(map, key.0, key.1) == Some(task_id),
{
    // Direct from definitions
}

// =============================================================================
// VERSION ORDERING CONNECTION
// =============================================================================
/// For an object, collect all versions that have assigned next-writers.
pub open spec fn assigned_versions_for_object(map: Map<ObjKey, TaskId>, obj_id: ObjId) -> Set<
    SeqNum,
> {
    Set::new(|ver: SeqNum| map.contains_key((obj_id, ver)))
}

/// Property: If log respects version order, the next-writer assignments
/// correspond to log position.
///
/// This is a key lemma for the refinement proof: tasks that write earlier
/// versions in the log appear before tasks that write later versions.
///
/// NOTE: This is a specification placeholder. The actual property will be
/// proven in refinement.rs with proper version tracking.
pub open spec fn next_writer_respects_log_order(
    map: Map<ObjKey, TaskId>,
    obj_id: ObjId,
    log_order: Seq<TaskId>,  // Tasks in log order that write to obj_id
) -> bool {
    forall|i: int, j: int, ver_i: SeqNum, ver_j: SeqNum|
        #![trigger map[(obj_id, ver_i)], map[(obj_id, ver_j)], log_order[i], log_order[j]]
        0 <= i < j < log_order.len() && map.contains_key((obj_id, ver_i)) && map[(obj_id, ver_i)]
            == log_order[i] && map.contains_key((obj_id, ver_j)) && map[(obj_id, ver_j)]
            == log_order[j] ==> ver_i.value < ver_j.value
}

// =============================================================================
// INTEGRATION WITH DependencyControllerSpec
// =============================================================================
/// Wrapper: Extract next-writer map from DependencyControllerSpec's ConcurrentMapSpec.
pub open spec fn get_next_writer_map(map_spec: ConcurrentMapSpec) -> Map<ObjKey, TaskId> {
    map_spec.contents
}

/// Lemma: DependencyControllerSpec operations preserve monotonicity.
pub proof fn lemma_dependency_controller_preserves_monotone(
    old_map: ConcurrentMapSpec,
    new_map: ConcurrentMapSpec,
    next_keys: Seq<ObjKey>,
    task_id: TaskId,
)
    requires
// new_map is the result of applying next_keys insertions to old_map

        forall|i: int| 0 <= i < next_keys.len() ==> new_map.contains_key(next_keys[i]),
        // All existing keys preserved
        forall|key: ObjKey|
            old_map.contains_key(key) ==> new_map.contains_key(key) && new_map.contents[key]
                == old_map.contents[key],
    ensures
        next_writer_monotone(old_map.contents, new_map.contents),
{
    // Need to prove: forall|key: ObjKey| old_map.contents.contains_key(key)
    //   ==> (new_map.contents.contains_key(key) && new_map.contents[key] == old_map.contents[key])
    //
    // The precondition states same thing but with old_map.contains_key(key)
    // which is defined as old_map.contents.contains_key(key).
    //
    // The issue is Verus needs help instantiating the precondition quantifier.
    assert forall|key: ObjKey| #[trigger] old_map.contents.contains_key(key) implies (
    new_map.contents.contains_key(key) && new_map.contents[key] == old_map.contents[key]) by {
        // Step 1: old_map.contents.contains_key(key) == old_map.contains_key(key) by definition
        // Step 2: From precondition (instantiated at key):
        //         old_map.contains_key(key) ==> new_map.contains_key(key) && ...
        // Step 3: new_map.contains_key(key) == new_map.contents.contains_key(key) by definition
        // Explicitly trigger the precondition by referencing old_map.contains_key(key)
        if old_map.contents.contains_key(key) {
            assert(old_map.contains_key(key));  // unfold contains_key definition
            // Now precondition fires: new_map.contains_key(key) && ...
            assert(new_map.contains_key(key));
            assert(new_map.contents.contains_key(key));  // unfold back
            assert(new_map.contents[key] == old_map.contents[key]);
        }
    }
}

} // verus!
