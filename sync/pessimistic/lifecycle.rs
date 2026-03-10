// Copyright (c) Mysten Labs, Inc.
// SPDX-License-Identifier: Apache-2.0
//! Full task lifecycle: register → await → commit → signal.
//!
//! `lifecycle_with_controller` is the single lifecycle proof corresponding
//! to the production `spawn_task`.  Deps are derived from a `DepController`
//! via `register_task`; commit calls `commit_and_prove` and returns a linear
//! `CommitProof` enforcing commit-before-signal ordering.
use super::dep_controller::*;
use super::protocol::{commit_and_prove, CommitProof};
use super::runtime::TrustedNotifyAdapter;
use crate::framework::boundary::head_version;
use crate::framework::ghost_state::*;
use crate::framework::types::*;
use vstd::prelude::*;
use vstd::set::Set;

verus! {

/// Lifecycle proof using the dep_controller (`register_task` path).
///
/// Deps are derived from the controller rather than supplied by the caller.
/// Returns a linear `CommitProof` that enforces commit-before-signal ordering.
/// This is the ghost-level counterpart to the production `spawn_task`.
///
/// 1. `register_task`     — trusted: models production registration, derives deps
/// 2. `await_deps_proof`  — trusted: establish all_deps_resolved
/// 3. `commit_and_prove`  — VERIFIED: advance ghost state + produce CommitProof
pub proof fn lifecycle_with_controller(
    task_id: TaskId,
    write_set: Set<ObjId>,
    tracked ctrl: DepController,
    tracked dep_state: &mut DepState,
) -> (tracked result: (CommitProof, DepController))
    requires
        !old(dep_state).completed_tasks.contains(task_id),
        forall|obj: ObjId|
            write_set.contains(obj) && old(dep_state).head.contains_key(obj) ==> old(
                dep_state,
            ).head[obj].value < u64::MAX,
        forall|obj: ObjId|
            write_set.contains(obj) ==> registered_version(ctrl, obj).value >= head_version(
                old(dep_state).head,
                obj,
            ).value,
        controller_inv(ctrl, *old(dep_state)),
        // Overflow guard on registered versions (new objects default to INITIAL_VERSION=2,
        // far from u64::MAX, so only previously-registered objects need the guard).
        forall|obj: ObjId|
            write_set.contains(obj) && ctrl.registered.contains_key(obj)
                ==> ctrl.registered[obj].value < u64::MAX,
    ensures
        dep_state.completed_tasks == old(dep_state).completed_tasks.insert(task_id),
        forall|obj: ObjId|
            write_set.contains(obj) ==> dep_state.head.contains_key(obj) && dep_state.head[obj]
                == head_version(old(dep_state).head, obj).next_spec(),
        forall|obj: ObjId|
            !write_set.contains(obj) && old(dep_state).head.contains_key(obj)
                ==> dep_state.head.contains_key(obj) && dep_state.head[obj] == old(
                dep_state,
            ).head[obj],
        result.0.task_id == task_id,
        result.0.writes == write_set,
{
    // 1. Register task (trusted — produces permit + updated controller)
    let tracked reg = register_task(ctrl, task_id, write_set, dep_state);
    let tracked Registration { permit, controller: new_ctrl } = reg;

    // 2. Await dependencies (trusted — establishes all_deps_resolved)
    TrustedNotifyAdapter::await_deps_proof(&permit, dep_state);

    // 3. Commit and produce proof (VERIFIED)
    let tracked proof = commit_and_prove(dep_state, permit);

    (proof, new_ctrl)
}

} // verus!
