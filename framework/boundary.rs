// Copyright (c) Mysten Labs, Inc.
// SPDX-License-Identifier: Apache-2.0
//! Boundary contract: the central verified operation.
//!
//! `commit_effects` is the single proof obligation for any concurrency-control
//! scheme.  Its precondition requires all deps resolved; its postcondition
//! advances `head` by +1 for each written object and records the task as
//! completed.
use super::ghost_state::*;
use super::store::{write_data_objs, CommitStore, ReadWrite, StoreHandle};
use super::types::*;
use std::vec::Vec;
use vstd::map::Map;
use vstd::prelude::*;
use vstd::set::Set;

verus! {

/// Current version of an object: existing value or INITIAL_VERSION for new objects.
pub open spec fn head_version(head: Map<ObjId, SeqNum>, obj: ObjId) -> SeqNum {
    if head.contains_key(obj) {
        head[obj]
    } else {
        SeqNum { value: INITIAL_VERSION }
    }
}

/// Advance head by +1 for every object in `writes`.
/// Written objects are added to the domain if not already present (new objects
/// start at INITIAL_VERSION and advance to INITIAL_VERSION+1).
/// Objects not in `writes` keep their current version.
pub open spec fn advance_head(head: Map<ObjId, SeqNum>, writes: Set<ObjId>) -> Map<ObjId, SeqNum> {
    Map::new(
        |obj: ObjId| head.contains_key(obj) || writes.contains(obj),
        |obj: ObjId|
            if writes.contains(obj) {
                head_version(head, obj).next_spec()
            } else {
                head[obj]
            },
    )
}

/// Ghost-only commit step.
///
/// Consumes a `TaskPermit` (linear ghost token) and advances `DepState`:
///   - `head[obj] += 1` for each written object
///   - `completed_tasks` gains the permit's task_id
///
/// This is a `proof fn` — it manipulates ghost state only.
pub proof fn commit_effects_ghost(tracked dep_state: &mut DepState, tracked permit: TaskPermit)
    requires
        all_deps_resolved(*old(dep_state), permit),
        !old(dep_state).completed_tasks.contains(permit.task_id),
        forall|obj: ObjId|
            permit.writes.contains(obj) && old(dep_state).head.contains_key(obj) ==> old(
                dep_state,
            ).head[obj].value < u64::MAX,
    ensures
        dep_state.head == advance_head(old(dep_state).head, permit.writes),
        forall|obj: ObjId|
            permit.writes.contains(obj) ==> dep_state.head.contains_key(obj) && dep_state.head[obj]
                == head_version(old(dep_state).head, obj).next_spec(),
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
        && dep_state.head[obj] == head_version(old(dep_state).head, obj).next_spec() by {
        // advance_head domain: writes.contains(obj) expands domain to include new objects
        // advance_head value: head_version(head, obj).next_spec() for written objects
    }
    assert forall|obj: ObjId|
        !permit.writes.contains(obj) && old(dep_state).head.contains_key(
            obj,
        ) implies dep_state.head.contains_key(obj) && dep_state.head[obj] == old(
        dep_state,
    ).head[obj] by {
        // advance_head domain: head.contains_key(obj) keeps non-written existing objects
        // advance_head value: head[obj] unchanged for non-written objects
    }
}

/// Runtime + ghost commit step.
///
/// Applies concrete writes to the store and then advances the verified ghost
/// state under the same dependency contract.
pub fn commit_effects<S: CommitStore>(
    store: &StoreHandle<S, ReadWrite>,
    task_id: u64,
    writes: &Vec<(ObjId, S::Value)>,
    Tracked(dep_state): Tracked<&mut DepState>,
    Tracked(permit): Tracked<TaskPermit>,
)
    requires
        all_deps_resolved(*old(dep_state), permit),
        !old(dep_state).completed_tasks.contains(permit.task_id),
        permit.task_id == task_id,
        write_data_objs(writes@) == permit.writes,
        forall|obj: ObjId|
            permit.writes.contains(obj) && old(dep_state).head.contains_key(obj) ==> old(
                dep_state,
            ).head[obj].value < u64::MAX,
    ensures
        dep_state.head == advance_head(old(dep_state).head, permit.writes),
        dep_state.completed_tasks == old(dep_state).completed_tasks.insert(permit.task_id),
{
    store.apply(task_id, writes);
    proof {
        commit_effects_ghost(dep_state, permit);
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
        // new head = head_version(old, obj).next_spec() = old[obj] + 1 >= old[obj] >= ver
        // head_version uses old[obj] since obj is in old_state.head (from resolved precond)
        assert(head_version(old_state.head, obj) == old_state.head[obj]);
        assert(old_state.head[obj].value < u64::MAX);
        assert(new_state.head[obj] == head_version(old_state.head, obj).next_spec());
        assert(new_state.head[obj].value == old_state.head[obj].value + 1);
        assert(ver.value <= new_state.head[obj].value);
    } else {
        // new head = old >= ver
        assert(new_state.head[obj] == old_state.head[obj]);
    }
}

proof fn lemma_advance_head_writes_value(head: Map<ObjId, SeqNum>, writes: Set<ObjId>, obj: ObjId)
    requires
        writes.contains(obj),
        head_version(head, obj).value < u64::MAX,
    ensures
        advance_head(head, writes).contains_key(obj),
        advance_head(head, writes)[obj] == head_version(head, obj).next_spec(),
{
    let advanced = advance_head(head, writes);
    assert(advanced.contains_key(obj));
    assert(advanced[obj] == head_version(head, obj).next_spec());
}

proof fn lemma_head_version_preserved_by_disjoint_advance(
    head: Map<ObjId, SeqNum>,
    writes: Set<ObjId>,
    obj: ObjId,
)
    requires
        !writes.contains(obj),
        forall|o: ObjId| writes.contains(o) && head.contains_key(o) ==> head[o].value < u64::MAX,
    ensures
        head_version(advance_head(head, writes), obj) == head_version(head, obj),
{
    let advanced = advance_head(head, writes);
    if head.contains_key(obj) {
        assert(advanced.contains_key(obj));
        assert(advanced[obj] == head[obj]);
        assert(head_version(advanced, obj) == advanced[obj]);
        assert(head_version(head, obj) == head[obj]);
    } else {
        assert(!advanced.contains_key(obj));
        assert(head_version(advanced, obj).value == INITIAL_VERSION);
        assert(head_version(head, obj).value == INITIAL_VERSION);
    }
}

/// `advance_head` commutes for disjoint write sets.
///
/// If tasks A and B touch non-overlapping objects, applying them in either
/// order produces the same head state.  This is the key lemma for
/// schedule-independence: two independent tasks can execute in any order
/// and still arrive at the same ghost state.
///
/// Used to justify `valid_execution_trace`'s fixed-order log: any permutation
/// of mutually-independent transactions is equivalent to the canonical order.
pub proof fn lemma_advance_head_commutes(
    head: Map<ObjId, SeqNum>,
    writes_a: Set<ObjId>,
    writes_b: Set<ObjId>,
)
    requires
        writes_a.disjoint(writes_b),
        forall|obj: ObjId|
            writes_a.contains(obj) && head.contains_key(obj) ==> head[obj].value < u64::MAX,
        forall|obj: ObjId|
            writes_b.contains(obj) && head.contains_key(obj) ==> head[obj].value < u64::MAX,
    ensures
        advance_head(advance_head(head, writes_a), writes_b) == advance_head(
            advance_head(head, writes_b),
            writes_a,
        ),
{
    let h_a = advance_head(head, writes_a);
    let h_b = advance_head(head, writes_b);
    let ab = advance_head(h_a, writes_b);
    let ba = advance_head(h_b, writes_a);

    assert(ab =~= ba) by {
        // Domain equality: both equal head.contains_key(obj) || writes_a.contains(obj) || writes_b.contains(obj)
        assert forall|obj: ObjId| ab.contains_key(obj) == ba.contains_key(obj) by {}

        // Value equality: case-split on which write set (if any) contains obj
        assert forall|obj: ObjId| ab.contains_key(obj) implies #[trigger] ab[obj] == ba[obj] by {
            if writes_a.contains(obj) {
                assert(!writes_b.contains(obj));
                assert(head_version(head, obj).value < u64::MAX) by {
                    if head.contains_key(obj) {
                        assert(head_version(head, obj) == head[obj]);
                        assert(head[obj].value < u64::MAX);
                    } else {
                        assert(head_version(head, obj).value == INITIAL_VERSION);
                    }
                }
                lemma_advance_head_writes_value(head, writes_a, obj);
                assert(h_a.contains_key(obj));
                assert(h_a[obj] == head_version(head, obj).next_spec());
                lemma_head_version_preserved_by_disjoint_advance(head, writes_b, obj);
                assert(head_version(h_b, obj).value < u64::MAX);
                lemma_advance_head_writes_value(h_b, writes_a, obj);
                assert(ba[obj] == head_version(h_b, obj).next_spec());
                assert(ab[obj] == h_a[obj]);
            } else if writes_b.contains(obj) {
                assert(!writes_a.contains(obj));
                assert(head_version(head, obj).value < u64::MAX) by {
                    if head.contains_key(obj) {
                        assert(head_version(head, obj) == head[obj]);
                        assert(head[obj].value < u64::MAX);
                    } else {
                        assert(head_version(head, obj).value == INITIAL_VERSION);
                    }
                }
                lemma_advance_head_writes_value(head, writes_b, obj);
                assert(h_b.contains_key(obj));
                assert(h_b[obj] == head_version(head, obj).next_spec());
                lemma_head_version_preserved_by_disjoint_advance(head, writes_a, obj);
                assert(head_version(h_a, obj).value < u64::MAX);
                lemma_advance_head_writes_value(h_a, writes_b, obj);
                assert(ab[obj] == head_version(h_a, obj).next_spec());
                assert(ba[obj] == h_b[obj]);
            } else {
                assert(head.contains_key(obj));
                assert(h_a[obj] == head[obj]);
                assert(h_b[obj] == head[obj]);
                assert(ab[obj] == h_a[obj]);
                assert(ba[obj] == h_b[obj]);
            }
        }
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
