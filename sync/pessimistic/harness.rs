// Copyright (c) Mysten Labs, Inc.
// SPDX-License-Identifier: Apache-2.0
//! End-to-end proof harnesses for pessimistic scheduling.
use super::dep_controller::*;
use super::protocol::*;
use super::runtime::TrustedNotifyAdapter;
use crate::framework::boundary::{
    advance_head, commit_effects_ghost as commit_effects, head_version,
};
use crate::framework::ghost_state::*;
use crate::framework::types::*;
use vstd::map::Map;
use vstd::prelude::*;
use vstd::set::Set;

verus! {

proof fn commit_single_object(
    tracked dep_state: &mut DepState,
    task_id: TaskId,
    obj: ObjId,
    deps: Map<ObjId, SeqNum>,
) -> (next_version: SeqNum)
    requires
        old(dep_state).head.contains_key(obj),
        all_deps_resolved(
            *old(dep_state),
            TaskPermit { task_id, deps, writes: Set::empty().insert(obj) },
        ),
        !old(dep_state).completed_tasks.contains(task_id),
        old(dep_state).head[obj].value < u64::MAX,
    ensures
        next_version == old(dep_state).head[obj].next_spec(),
        dep_state.head.contains_key(obj),
        dep_state.head[obj] == next_version,
        dep_state.head == advance_head(old(dep_state).head, Set::empty().insert(obj)),
        dep_state.completed_tasks == old(dep_state).completed_tasks.insert(task_id),
{
    let tracked permit = TaskPermit { task_id, deps, writes: Set::empty().insert(obj) };
    commit_effects(dep_state, permit);
    dep_state.head[obj]
}

/// One task writes one object.
pub proof fn harness_single_task_one_object() {
    let obj = ObjId { id: 1 };
    let task_id: TaskId = 100;
    let init_ver = SeqNum { value: INITIAL_VERSION };

    let tracked mut dep_state = DepState {
        head: Map::empty().insert(obj, init_ver),
        completed_tasks: Set::empty(),
    };

    let v1 = commit_single_object(&mut dep_state, task_id, obj, Map::empty());
    assert(v1 == init_ver.next_spec());
    assert(dep_state.head[obj].value == INITIAL_VERSION + 1);
}

/// Independent writes commute through the boundary contract.
pub proof fn harness_independent_objects() {
    let o1 = ObjId { id: 1 };
    let o2 = ObjId { id: 2 };
    let init_ver = SeqNum { value: INITIAL_VERSION };

    let tracked mut dep_state = DepState {
        head: Map::empty().insert(o1, init_ver).insert(o2, init_ver),
        completed_tasks: Set::empty(),
    };

    let v1 = commit_single_object(&mut dep_state, 1, o1, Map::empty());
    assert(dep_state.head.contains_key(o2));
    assert(dep_state.head[o2] == init_ver);
    let v2 = commit_single_object(&mut dep_state, 2, o2, Map::empty());

    assert(v1 == init_ver.next_spec());
    assert(v2 == init_ver.next_spec());
    assert(dep_state.head[o1] == init_ver.next_spec());
    assert(dep_state.head[o2] == init_ver.next_spec());
}

/// A three-task chain on one object exercises the inductive dependency story.
pub proof fn harness_three_task_chain() {
    let obj = ObjId { id: 1 };
    let v0 = SeqNum { value: INITIAL_VERSION };

    let tracked mut dep_state = DepState {
        head: Map::empty().insert(obj, v0),
        completed_tasks: Set::empty(),
    };

    let v1 = commit_single_object(&mut dep_state, 1, obj, Map::empty());
    assert(resolved(dep_state, obj, v1));

    let v2 = commit_single_object(&mut dep_state, 2, obj, Map::empty().insert(obj, v1));
    assert(resolved(dep_state, obj, v2));

    let v3 = commit_single_object(&mut dep_state, 3, obj, Map::empty().insert(obj, v2));

    assert(v3.value == INITIAL_VERSION + 3);
    assert(dep_state.completed_tasks.contains(1));
    assert(dep_state.completed_tasks.contains(2));
    assert(dep_state.completed_tasks.contains(3));
}

/// Controller registration, invariant preservation, and `CommitProof` flow.
pub proof fn harness_controller_commit_flow() {
    let obj = ObjId { id: 1 };
    let writes = Set::empty().insert(obj);
    let init_ver = SeqNum { value: INITIAL_VERSION };

    let tracked mut dep_state = DepState {
        head: Map::empty().insert(obj, init_ver),
        completed_tasks: Set::empty(),
    };

    let tracked ctrl = init_controller(&dep_state);
    assert(controller_inv(ctrl, dep_state));
    assert(ctrl.registered[obj] == init_ver);

    let tracked reg1 = register_task(ctrl, 1, writes, &dep_state);
    let tracked Registration { permit: p1, controller: ctrl1 } = reg1;
    TrustedNotifyAdapter::await_deps_proof(&p1, &dep_state);

    let ghost dep_before_1 = dep_state;
    let v1 = head_version(dep_state.head, obj).next_spec();
    commit_effects(&mut dep_state, p1);
    lemma_commit_preserves_controller_inv(ctrl1, dep_before_1, dep_state, writes);

    assert(controller_inv(ctrl1, dep_state));
    assert(dep_state.head[obj] == v1);

    let tracked reg2 = register_task(ctrl1, 2, writes, &dep_state);
    let tracked Registration { permit: p2, controller: ctrl2 } = reg2;
    TrustedNotifyAdapter::await_deps_proof(&p2, &dep_state);

    let ghost dep_before_2 = dep_state;
    let tracked proof = commit_and_prove(&mut dep_state, p2);
    lemma_commit_preserves_controller_inv(ctrl2, dep_before_2, dep_state, writes);

    assert(controller_inv(ctrl2, dep_state));
    assert(proof.task_id == 2);
    assert(proof.writes == writes);
    assert(commit_proof_valid(proof, dep_state));
    assert(dep_state.head[obj] == v1.next_spec());
    assert(dep_state.head[obj].value == INITIAL_VERSION + 2);
}

} // verus!
