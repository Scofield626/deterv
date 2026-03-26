// Copyright (c) Mysten Labs, Inc.
// SPDX-License-Identifier: Apache-2.0
//! Ghost state for the verification framework.
//!
//! Defines `DepState` (shared per-object committed versions) and `TaskPermit`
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
pub tracked struct TaskPermit {
    pub ghost task_id: TaskId,
    pub ghost deps: Map<ObjId, SeqNum>,
    pub ghost writes: Set<ObjId>,
}

/// A dependency key (obj, ver) is resolved when `ver <= head[obj]`.
pub open spec fn resolved(s: DepState, obj: ObjId, ver: SeqNum) -> bool {
    s.head.contains_key(obj) && ver.value <= s.head[obj].value
}

/// All dependency keys in a permit are resolved in the current state.
pub open spec fn all_deps_resolved(s: DepState, permit: TaskPermit) -> bool {
    forall|obj: ObjId| permit.deps.contains_key(obj) ==> resolved(s, obj, permit.deps[obj])
}

} // verus!
