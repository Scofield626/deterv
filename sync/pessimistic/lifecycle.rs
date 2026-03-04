// Copyright (c) Mysten Labs, Inc.
// SPDX-License-Identifier: Apache-2.0
//! Full task lifecycle: mint → await → exec → commit → notify.
//!
//! `pessimistic_lifecycle` orchestrates the ghost-level lifecycle of a single
//! task under pessimistic scheduling.  The commit step is the only verified
//! operation; the await step is trusted.
use super::permit_mint::mint_permit;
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

} // verus!
