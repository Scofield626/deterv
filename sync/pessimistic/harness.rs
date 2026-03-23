// Copyright (c) Mysten Labs, Inc.
// SPDX-License-Identifier: Apache-2.0
//! End-to-end proof harnesses for pessimistic scheduling.
//!
//! Each harness constructs concrete ghost state and invokes the framework
//! operations, demonstrating that the proof obligations discharge.
use super::dep_controller::*;
use super::protocol::*;
use crate::framework::boundary::{
    advance_head, commit_effects_ghost as commit_effects, head_version,
};
use crate::framework::ghost_state::*;
use crate::framework::types::*;
use vstd::map::Map;
use vstd::prelude::*;
use vstd::set::Set;

verus! {

// =========================================================================
// Harness 1: Single task, one object
// =========================================================================
/// One task writes one object, advancing head from INITIAL_VERSION to INITIAL_VERSION+1.
pub proof fn harness_single_task_one_object() {
    let obj = ObjId { id: 1 };
    let task_id: TaskId = 100;
    let init_ver = SeqNum { value: INITIAL_VERSION };

    let tracked mut dep_state = DepState {
        head: Map::empty().insert(obj, init_ver),
        completed_tasks: Set::empty(),
    };

    let tracked permit = Permit {
        task_id: task_id,
        deps: Map::empty(),
        writes: Set::empty().insert(obj),
    };

    // Precondition: no deps to resolve, so all_deps_resolved trivially holds
    assert(all_deps_resolved(dep_state, permit));

    commit_effects(&mut dep_state, permit);

    assert(dep_state.head[obj] == init_ver.next_spec());
    assert(dep_state.head[obj].value == INITIAL_VERSION + 1);
    assert(dep_state.completed_tasks.contains(task_id));
}

// =========================================================================
// Harness 2: Two tasks, same object (sequential chain)
// =========================================================================
/// T1 writes O, then T2 writes O.
/// T2's permit depends on (O, INITIAL_VERSION+1), which T1's commit establishes.
pub proof fn harness_two_tasks_same_object() {
    let obj = ObjId { id: 1 };
    let t1: TaskId = 1;
    let t2: TaskId = 2;
    let init_ver = SeqNum { value: INITIAL_VERSION };

    let tracked mut dep_state = DepState {
        head: Map::empty().insert(obj, init_ver),
        completed_tasks: Set::empty(),
    };

    // --- Task 1: no deps, writes obj ---
    let tracked permit1 = Permit {
        task_id: t1,
        deps: Map::empty(),
        writes: Set::empty().insert(obj),
    };
    assert(all_deps_resolved(dep_state, permit1));
    commit_effects(&mut dep_state, permit1);

    // After T1: head[obj] == INITIAL_VERSION + 1
    let v1 = init_ver.next_spec();
    assert(dep_state.head[obj] == v1);
    assert(dep_state.completed_tasks.contains(t1));

    // --- Task 2: depends on (obj, v1), writes obj ---
    let tracked permit2 = Permit {
        task_id: t2,
        deps: Map::empty().insert(obj, v1),
        writes: Set::empty().insert(obj),
    };

    // T1's postcondition establishes T2's precondition
    assert(resolved(dep_state, obj, v1));
    assert(all_deps_resolved(dep_state, permit2));

    commit_effects(&mut dep_state, permit2);

    // After T2: head[obj] == INITIAL_VERSION + 2
    assert(dep_state.head[obj] == v1.next_spec());
    assert(dep_state.head[obj].value == INITIAL_VERSION + 2);
    assert(dep_state.completed_tasks.contains(t1));
    assert(dep_state.completed_tasks.contains(t2));
}

// =========================================================================
// Harness 3: Two tasks, independent objects (non-interference)
// =========================================================================
/// T1 writes O1, T2 writes O2. No dependency between them.
pub proof fn harness_independent_objects() {
    let o1 = ObjId { id: 1 };
    let o2 = ObjId { id: 2 };
    let t1: TaskId = 1;
    let t2: TaskId = 2;
    let init_ver = SeqNum { value: INITIAL_VERSION };

    let tracked mut dep_state = DepState {
        head: Map::empty().insert(o1, init_ver).insert(o2, init_ver),
        completed_tasks: Set::empty(),
    };

    // --- Task 1: writes o1 ---
    let tracked permit1 = Permit {
        task_id: t1,
        deps: Map::empty(),
        writes: Set::empty().insert(o1),
    };
    assert(all_deps_resolved(dep_state, permit1));
    commit_effects(&mut dep_state, permit1);

    // o1 advanced, o2 unchanged
    assert(dep_state.head[o1] == init_ver.next_spec());
    assert(dep_state.head[o2] == init_ver);

    // --- Task 2: writes o2 ---
    let tracked permit2 = Permit {
        task_id: t2,
        deps: Map::empty(),
        writes: Set::empty().insert(o2),
    };
    assert(all_deps_resolved(dep_state, permit2));
    commit_effects(&mut dep_state, permit2);

    // Both advanced independently
    assert(dep_state.head[o1] == init_ver.next_spec());
    assert(dep_state.head[o2] == init_ver.next_spec());
    assert(dep_state.completed_tasks.contains(t1));
    assert(dep_state.completed_tasks.contains(t2));
}

// =========================================================================
// Harness 4: Three-task chain (full inductive argument)
// =========================================================================
/// T1 → T2 → T3 all write the same object O.
/// Demonstrates the full inductive chain: each task's postcondition
/// establishes the next task's precondition.
pub proof fn harness_three_task_chain() {
    let obj = ObjId { id: 1 };
    let t1: TaskId = 1;
    let t2: TaskId = 2;
    let t3: TaskId = 3;
    let v0 = SeqNum { value: INITIAL_VERSION };

    let tracked mut dep_state = DepState {
        head: Map::empty().insert(obj, v0),
        completed_tasks: Set::empty(),
    };

    // --- T1 ---
    let tracked p1 = Permit { task_id: t1, deps: Map::empty(), writes: Set::empty().insert(obj) };
    assert(all_deps_resolved(dep_state, p1));
    commit_effects(&mut dep_state, p1);
    let v1 = v0.next_spec();
    assert(dep_state.head[obj] == v1);

    // --- T2 ---
    let tracked p2 = Permit {
        task_id: t2,
        deps: Map::empty().insert(obj, v1),
        writes: Set::empty().insert(obj),
    };
    assert(resolved(dep_state, obj, v1));
    assert(all_deps_resolved(dep_state, p2));
    commit_effects(&mut dep_state, p2);
    let v2 = v1.next_spec();
    assert(dep_state.head[obj] == v2);

    // --- T3 ---
    let tracked p3 = Permit {
        task_id: t3,
        deps: Map::empty().insert(obj, v2),
        writes: Set::empty().insert(obj),
    };
    assert(resolved(dep_state, obj, v2));
    assert(all_deps_resolved(dep_state, p3));
    commit_effects(&mut dep_state, p3);
    let v3 = v2.next_spec();
    assert(dep_state.head[obj] == v3);

    // Final version == INITIAL_VERSION + 3
    assert(dep_state.head[obj].value == INITIAL_VERSION + 3);
    assert(dep_state.completed_tasks.contains(t1));
    assert(dep_state.completed_tasks.contains(t2));
    assert(dep_state.completed_tasks.contains(t3));
}

// =========================================================================
// Harness 5: Two-task chain via DepController
// =========================================================================
/// Two tasks write the same object, with deps managed by the controller.
/// Demonstrates that `register_task` correctly models per-object ver+1.
pub proof fn harness_dep_controller_two_task_chain() {
    let obj = ObjId { id: 1 };
    let t1: TaskId = 1;
    let t2: TaskId = 2;
    let init_ver = SeqNum { value: INITIAL_VERSION };
    let writes = Set::empty().insert(obj);

    let tracked mut dep_state = DepState {
        head: Map::empty().insert(obj, init_ver),
        completed_tasks: Set::empty(),
    };

    // Bootstrap controller from initial state
    let tracked ctrl = init_controller(&dep_state);
    // Trigger the init_controller postcondition quantifier via dep_state.head[obj]
    assert(dep_state.head[obj] == init_ver);
    assert(ctrl.registered[obj] == init_ver);
    assert(ctrl.registered.contains_key(obj));

    // --- Task 1: register, await, commit ---
    let tracked reg1 = register_task(ctrl, t1, writes, &dep_state);
    let tracked Registration { permit: p1, controller: ctrl1 } = reg1;

    // Trigger register_task postcondition: key_set.contains(obj) fires quantifier
    assert(writes.contains(obj));
    // ctrl1.registered[obj] was bumped to init_ver + 1
    assert(ctrl1.registered.contains_key(obj));
    assert(ctrl1.registered[obj].value == init_ver.value + 1);

    super::runtime::TrustedNotifyAdapter::await_deps_proof(&p1, &dep_state);

    // Snapshot old state for lemma_commit_preserves_controller_inv
    let ghost old_head = dep_state.head;
    let ghost old_completed = dep_state.completed_tasks;
    commit_effects(&mut dep_state, p1);

    let v1 = init_ver.next_spec();
    assert(dep_state.head[obj] == v1);

    // Prove controller_inv preserved after commit
    lemma_commit_preserves_controller_inv(
        ctrl1,
        DepState { head: old_head, completed_tasks: old_completed },
        dep_state,
        writes,
    );

    // --- Task 2: register with updated controller ---
    assert(controller_inv(ctrl1, dep_state));
    assert(ctrl1.registered.contains_key(obj));

    let tracked reg2 = register_task(ctrl1, t2, writes, &dep_state);
    let tracked Registration { permit: p2, controller: _ctrl2 } = reg2;

    super::runtime::TrustedNotifyAdapter::await_deps_proof(&p2, &dep_state);
    let tracked proof2 = commit_and_prove(&mut dep_state, p2);

    assert(dep_state.head[obj] == v1.next_spec());
    assert(dep_state.head[obj].value == INITIAL_VERSION + 2);
    assert(proof2.task_id == t2);
}

// =========================================================================
// Harness 6: CommitProof flow (structural commit-before-signal)
// =========================================================================
/// Demonstrates that a CommitProof can only be obtained after commit,
/// enforcing commit-before-signal ordering structurally.
pub proof fn harness_commit_proof_flow() {
    let obj = ObjId { id: 1 };
    let task_id: TaskId = 100;
    let init_ver = SeqNum { value: INITIAL_VERSION };

    let tracked mut dep_state = DepState {
        head: Map::empty().insert(obj, init_ver),
        completed_tasks: Set::empty(),
    };

    let tracked permit = Permit {
        task_id: task_id,
        deps: Map::empty(),
        writes: Set::empty().insert(obj),
    };

    assert(all_deps_resolved(dep_state, permit));

    // commit_and_prove produces the proof
    let tracked proof = commit_and_prove(&mut dep_state, permit);

    // The proof witnesses that commit occurred
    assert(proof.task_id == task_id);
    assert(proof.writes == Set::empty().insert(obj));
    // commit_and_prove ensures: writes.contains(obj) ==> new_versions.contains_key(obj)
    assert(proof.writes.contains(obj));
    assert(proof.new_versions.contains_key(obj));
    assert(proof.new_versions[obj] == init_ver.next_spec());
    assert(commit_proof_valid(proof, dep_state));

    // dep_state was updated
    assert(dep_state.completed_tasks.contains(task_id));
    assert(dep_state.head[obj] == init_ver.next_spec());
}

// =========================================================================
// Harness 7: Controller invariant preservation across three-task chain
// =========================================================================
/// Demonstrates that the controller invariant is preserved across a
/// three-task sequential chain on the same object.
pub proof fn harness_controller_invariant_three_tasks() {
    let obj = ObjId { id: 1 };
    let t1: TaskId = 1;
    let t2: TaskId = 2;
    let t3: TaskId = 3;
    let v0 = SeqNum { value: INITIAL_VERSION };
    let writes = Set::empty().insert(obj);

    let tracked mut dep_state = DepState {
        head: Map::empty().insert(obj, v0),
        completed_tasks: Set::empty(),
    };

    let tracked ctrl = init_controller(&dep_state);
    assert(controller_inv(ctrl, dep_state));
    // Trigger the init_controller postcondition quantifier via dep_state.head[obj]
    assert(dep_state.head[obj] == v0);
    assert(ctrl.registered[obj] == v0);
    assert(ctrl.registered.contains_key(obj));

    // --- T1 ---
    assert(writes.contains(obj));
    let tracked reg1 = register_task(ctrl, t1, writes, &dep_state);
    let tracked Registration { permit: p1, controller: ctrl1 } = reg1;
    assert(controller_inv(ctrl1, dep_state));
    assert(writes.contains(obj));
    assert(ctrl1.registered.contains_key(obj));

    super::runtime::TrustedNotifyAdapter::await_deps_proof(&p1, &dep_state);

    let ghost old_head1 = dep_state.head;
    let ghost old_completed1 = dep_state.completed_tasks;
    commit_effects(&mut dep_state, p1);
    let v1 = v0.next_spec();
    assert(dep_state.head[obj] == v1);

    // Prove invariant preserved after T1's commit
    lemma_commit_preserves_controller_inv(
        ctrl1,
        DepState { head: old_head1, completed_tasks: old_completed1 },
        dep_state,
        writes,
    );
    assert(controller_inv(ctrl1, dep_state));

    // --- T2 ---
    assert(writes.contains(obj));
    assert(ctrl1.registered.contains_key(obj));
    let tracked reg2 = register_task(ctrl1, t2, writes, &dep_state);
    let tracked Registration { permit: p2, controller: ctrl2 } = reg2;
    assert(controller_inv(ctrl2, dep_state));
    assert(writes.contains(obj));
    assert(ctrl2.registered.contains_key(obj));

    super::runtime::TrustedNotifyAdapter::await_deps_proof(&p2, &dep_state);

    let ghost old_head2 = dep_state.head;
    let ghost old_completed2 = dep_state.completed_tasks;
    commit_effects(&mut dep_state, p2);
    let v2 = v1.next_spec();
    assert(dep_state.head[obj] == v2);

    // Prove invariant preserved after T2's commit
    lemma_commit_preserves_controller_inv(
        ctrl2,
        DepState { head: old_head2, completed_tasks: old_completed2 },
        dep_state,
        writes,
    );
    assert(controller_inv(ctrl2, dep_state));

    // --- T3 ---
    assert(writes.contains(obj));
    assert(ctrl2.registered.contains_key(obj));
    let tracked reg3 = register_task(ctrl2, t3, writes, &dep_state);
    let tracked Registration { permit: p3, controller: ctrl3 } = reg3;
    assert(controller_inv(ctrl3, dep_state));

    super::runtime::TrustedNotifyAdapter::await_deps_proof(&p3, &dep_state);
    commit_effects(&mut dep_state, p3);
    let v3 = v2.next_spec();
    assert(dep_state.head[obj] == v3);

    // Final state
    assert(dep_state.head[obj].value == INITIAL_VERSION + 3);
    assert(dep_state.completed_tasks.contains(t1));
    assert(dep_state.completed_tasks.contains(t2));
    assert(dep_state.completed_tasks.contains(t3));
}

} // verus!
