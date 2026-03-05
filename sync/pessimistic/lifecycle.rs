// Copyright (c) Mysten Labs, Inc.
// SPDX-License-Identifier: Apache-2.0
//! Full task lifecycle: mint → await → exec → commit → notify.
//!
//! `pessimistic_lifecycle` orchestrates the ghost-level lifecycle of a single
//! task under pessimistic scheduling.  The commit step is the only verified
//! operation; the await step is trusted.
use super::dep_controller::*;
use super::permit_mint::mint_permit;
use super::protocol::{commit_and_prove, CommitProof};
use super::runtime::TrustedNotifyAdapter;
use crate::framework::boundary::{commit_effects, head_version};
use crate::framework::ghost_state::*;
use crate::framework::types::*;
use vstd::map::Map;
use vstd::prelude::*;
use vstd::set::Set;

verus! {

/// Pessimistic task lifecycle (proof-level).
///
/// 1. `mint_permit`       — trusted: construct ghost token
/// 2. `await_deps_proof`  — trusted: establish all_deps_resolved
/// 3. (business logic runs at runtime, orthogonal to ghost state)
/// 4. `commit_effects`    — VERIFIED: advance ghost state
pub proof fn pessimistic_lifecycle(
    task_id: TaskId,
    write_set: Set<ObjId>,
    deps: Map<ObjId, SeqNum>,
    tracked dep_state: &mut DepState,
)
    requires
        !old(dep_state).completed_tasks.contains(task_id),
        forall|obj: ObjId|
            write_set.contains(obj) && old(dep_state).head.contains_key(obj) ==> old(
                dep_state,
            ).head[obj].value < u64::MAX,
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
{
    // 1. Mint permit (trusted)
    let tracked permit = mint_permit(task_id, write_set, deps);

    // 2. Await dependencies (trusted — establishes all_deps_resolved)
    TrustedNotifyAdapter::await_deps_proof(&permit, dep_state);

    // 3. Commit effects (VERIFIED)
    commit_effects(dep_state, permit);
}

/// Pessimistic lifecycle v2: dep_controller flow with CommitProof.
///
/// Uses `register_task` to obtain a permit from the controller,
/// awaits deps, then calls `commit_and_prove` to produce a linear
/// `CommitProof` that can be consumed by `notify_successors`.
///
/// 1. `register_task`     — trusted: models production registration
/// 2. `await_deps_proof`  — trusted: establish all_deps_resolved
/// 3. `commit_and_prove`  — VERIFIED: advance ghost state + produce proof
pub proof fn pessimistic_lifecycle_v2(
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
        controller_inv(ctrl, *old(dep_state)),
        // All objects in write_set must be tracked by the controller
        forall|obj: ObjId| write_set.contains(obj) ==> ctrl.registered.contains_key(obj),
        // Overflow guard on registered versions
        forall|obj: ObjId| write_set.contains(obj) ==> ctrl.registered[obj].value < u64::MAX,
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
