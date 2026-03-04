// Copyright (c) Mysten Labs, Inc.
// SPDX-License-Identifier: Apache-2.0
//! Ghost state for the verification framework.
//!
//! Defines `DepState` (shared per-object committed versions) and `Permit`
//! (ephemeral per-task token), plus the `resolved` and `all_deps_resolved`
//! predicates used by the boundary contract.
use super::types::*;
use vstd::map::Map;
use vstd::prelude::*;
use vstd::set::Set;

verus! {

/// Shared ghost state tracking per-object committed versions.
///
/// `head[obj]` is the latest committed version for `obj`.
/// Monotonically increasing: head values only grow via `commit_effects`.
pub tracked struct DepState {
    pub ghost head: Map<ObjId, SeqNum>,
    pub ghost completed_tasks: Set<TaskId>,
}

/// Ephemeral per-task ghost token.
///
/// Consumed linearly at commit time to advance `DepState.head` for
/// each written object by exactly one version.
pub tracked struct Permit {
    pub ghost task_id: TaskId,
    pub ghost deps: Map<ObjId, SeqNum>,
    pub ghost writes: Set<ObjId>,
}

/// A dependency key (obj, ver) is resolved when `ver <= head[obj]`.
pub open spec fn resolved(s: DepState, obj: ObjId, ver: SeqNum) -> bool {
    s.head.contains_key(obj) && ver.value <= s.head[obj].value
}

/// All dependency keys in a permit are resolved in the current state.
pub open spec fn all_deps_resolved(s: DepState, permit: Permit) -> bool {
    forall|obj: ObjId| permit.deps.contains_key(obj) ==> resolved(s, obj, permit.deps[obj])
}

// =========================================================================
// Monotonicity lemmas
// =========================================================================
/// If `resolved(s, obj, ver)` holds and `head` only increases (or stays),
/// then the key remains resolved.
pub proof fn lemma_resolved_monotone(s_old: DepState, s_new: DepState, obj: ObjId, ver: SeqNum)
    requires
        resolved(s_old, obj, ver),
        s_new.head.contains_key(obj),
        s_old.head[obj].value <= s_new.head[obj].value,
    ensures
        resolved(s_new, obj, ver),
{
    // ver.value <= s_old.head[obj].value <= s_new.head[obj].value
}

/// Advancing head[O] does not affect head[P] for P != O.
pub proof fn lemma_advance_preserves_other_objects(
    s_old: DepState,
    s_new: DepState,
    advanced_obj: ObjId,
    other_obj: ObjId,
)
    requires
        advanced_obj != other_obj,
        s_old.head.contains_key(other_obj),
        s_new.head.contains_key(other_obj),
        s_new.head[other_obj] == s_old.head[other_obj],
    ensures
        forall|ver: SeqNum| resolved(s_old, other_obj, ver) ==> resolved(s_new, other_obj, ver),
{
    assert forall|ver: SeqNum| resolved(s_old, other_obj, ver) implies resolved(
        s_new,
        other_obj,
        ver,
    ) by {
        // s_new.head[other_obj] == s_old.head[other_obj], so the inequality is preserved
    }
}

} // verus!
