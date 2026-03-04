// Copyright (c) Mysten Labs, Inc.
// SPDX-License-Identifier: Apache-2.0
//! End-to-end proof harnesses for pessimistic scheduling.
//!
//! Each harness constructs concrete ghost state and invokes the framework
//! operations, demonstrating that the proof obligations discharge.
use crate::framework::boundary::{advance_head, commit_effects};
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

} // verus!
