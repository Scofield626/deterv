// Copyright (c) Mysten Labs, Inc.
// SPDX-License-Identifier: Apache-2.0
//! Boundary contract: the central verified operation.
//!
//! `commit_effects` is the single proof obligation for any concurrency-control
//! scheme.  Its precondition requires all deps resolved; its postcondition
//! advances `head` by +1 for each written object and records the task as
//! completed.
use super::ghost_state::*;
use super::types::*;
use vstd::map::Map;
use vstd::prelude::*;
use vstd::set::Set;

verus! {

/// Advance head by +1 for every object in `writes`.
/// Objects not in `writes` keep their current version.
pub open spec fn advance_head(head: Map<ObjId, SeqNum>, writes: Set<ObjId>) -> Map<ObjId, SeqNum> {
    Map::new(
        |obj: ObjId| head.contains_key(obj),
        |obj: ObjId|
            if writes.contains(obj) {
                head[obj].next_spec()
            } else {
                head[obj]
            },
    )
}

/// The central boundary operation.
///
/// Consumes a `Permit` (linear ghost token) and advances `DepState`:
///   - `head[obj] += 1` for each written object
///   - `completed_tasks` gains the permit's task_id
///
/// This is a `proof fn` — it manipulates ghost state only.
pub proof fn commit_effects(tracked dep_state: &mut DepState, tracked permit: Permit)
    requires
        all_deps_resolved(*old(dep_state), permit),
        forall|obj: ObjId| permit.writes.contains(obj) ==> old(dep_state).head.contains_key(obj),
        !old(dep_state).completed_tasks.contains(permit.task_id),
    ensures
        dep_state.head == advance_head(old(dep_state).head, permit.writes),
        forall|obj: ObjId|
            permit.writes.contains(obj) ==> dep_state.head.contains_key(obj) && dep_state.head[obj]
                == old(dep_state).head[obj].next_spec(),
        forall|obj: ObjId|
            !permit.writes.contains(obj) && old(dep_state).head.contains_key(obj)
                ==> dep_state.head.contains_key(obj) && dep_state.head[obj] == old(
                dep_state,
            ).head[obj],
        dep_state.completed_tasks == old(dep_state).completed_tasks.insert(permit.task_id),
{
    *dep_state =
    DepState {
        head: advance_head(old(dep_state).head, permit.writes),
        completed_tasks: old(dep_state).completed_tasks.insert(permit.task_id),
    };
    // Prove the per-object postconditions from advance_head definition
    assert forall|obj: ObjId| permit.writes.contains(obj) implies dep_state.head.contains_key(obj)
        && dep_state.head[obj] == old(dep_state).head[obj].next_spec() by {
        // advance_head maps written objects to head[obj].next_spec()
        // Domain predicate: head.contains_key(obj) — given by precondition
    }
    assert forall|obj: ObjId|
        !permit.writes.contains(obj) && old(dep_state).head.contains_key(
            obj,
        ) implies dep_state.head.contains_key(obj) && dep_state.head[obj] == old(
        dep_state,
    ).head[obj] by {
        // advance_head maps non-written objects to head[obj] unchanged
    }
}

// =========================================================================
// Monotonicity lemmas
// =========================================================================
/// Commit does not invalidate any previously resolved key.
///
/// Since `advance_head` only increases versions (by +1 for writes) and
/// preserves versions for non-writes, any key that was resolved before
/// the commit remains resolved after.
pub proof fn lemma_commit_preserves_resolved(
    old_state: DepState,
    new_state: DepState,
    writes: Set<ObjId>,
    obj: ObjId,
    ver: SeqNum,
)
    requires
        resolved(old_state, obj, ver),
        new_state.head == advance_head(old_state.head, writes),
        // Written objects must have head < u64::MAX (for +1 advancement)
        forall|o: ObjId| #[trigger]
            writes.contains(o) && old_state.head.contains_key(o) ==> old_state.head[o].value
                < u64::MAX,
    ensures
        resolved(new_state, obj, ver),
{
    assert(old_state.head.contains_key(obj));
    assert(new_state.head.contains_key(obj));

    if writes.contains(obj) {
        // new head = old + 1 >= old >= ver
        assert(old_state.head[obj].value < u64::MAX);
        assert(new_state.head[obj].value >= old_state.head[obj].value);
        assert(ver.value <= new_state.head[obj].value);
    } else {
        // new head = old >= ver
        assert(new_state.head[obj] == old_state.head[obj]);
    }
}

/// Inductive chain: task k's postcondition establishes task k+1's precondition.
///
/// If task k writes object O and advances head[O] to v+1,
/// then task k+1 whose permit requires (O, v+1) has that dep resolved.
pub proof fn lemma_inductive_chain(dep_state: DepState, obj: ObjId, v: SeqNum)
    requires
        dep_state.head.contains_key(obj),
        dep_state.head[obj].value == v.value + 1,
        v.value < u64::MAX,
    ensures
        resolved(dep_state, obj, v.next_spec()),
{
    // v.next_spec().value == v.value + 1 == dep_state.head[obj].value
    // so v.next_spec().value <= dep_state.head[obj].value
}

} // verus!
