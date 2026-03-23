// Copyright (c) Mysten Labs, Inc.
// SPDX-License-Identifier: Apache-2.0
//! Plain tracked implementation of `commit_effects`.
//!
//! Validates that the framework types and boundary contract compile and
//! verify using Verus's `tracked` keyword for linear ghost management.
//! This module re-exports the framework's `commit_effects` and provides
//! harness proofs demonstrating end-to-end usage.
use crate::framework::boundary::{advance_head, commit_effects_ghost as commit_effects};
use crate::framework::ghost_state::*;
use crate::framework::types::*;
use vstd::map::Map;
use vstd::prelude::*;
use vstd::set::Set;

verus! {

/// Harness: single-object commit via tracked ghost structs.
pub proof fn harness_single_object_commit() {
    let obj = ObjId { id: 1 };
    let task_id: TaskId = 42;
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
    commit_effects(&mut dep_state, permit);

    assert(dep_state.head.contains_key(obj));
    assert(dep_state.head[obj] == init_ver.next_spec());
    assert(dep_state.completed_tasks.contains(task_id));
}

} // verus!
