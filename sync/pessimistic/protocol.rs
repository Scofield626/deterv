// Copyright (c) Mysten Labs, Inc.
// SPDX-License-Identifier: Apache-2.0
//! Linear commit proof protocol.
//!
//! `CommitProof` is a linear ghost token produced by `commit_and_prove`,
//! which wraps the verified `commit_effects` operation.  Possessing a
//! `CommitProof` is structural evidence that the commit has occurred,
//! enforcing commit-before-signal ordering.
use crate::framework::boundary::{
    advance_head, commit_effects_ghost as commit_effects, head_version,
};
use crate::framework::ghost_state::*;
use crate::framework::types::*;
use vstd::map::Map;
use vstd::prelude::*;
use vstd::set::Set;

verus! {

/// Linear proof token witnessing that a commit has occurred.
///
/// Produced by `commit_and_prove`; consumed by `notify_successors`.
/// The existence of this token is structural evidence that the task
/// committed before signaling successors.
pub tracked struct CommitProof {
    pub ghost task_id: TaskId,
    pub ghost writes: Set<ObjId>,
    pub ghost new_versions: Map<ObjId, SeqNum>,
}

/// Predicate: the commit proof is valid with respect to the given state.
pub open spec fn commit_proof_valid(proof: CommitProof, dep_state: DepState) -> bool {
    &&& dep_state.completed_tasks.contains(proof.task_id)
    &&& forall|obj: ObjId|
        proof.writes.contains(obj) ==> dep_state.head.contains_key(obj) && dep_state.head[obj]
            == proof.new_versions[obj]
    &&& forall|obj: ObjId| proof.writes.contains(obj) ==> proof.new_versions.contains_key(obj)
}

/// Build the canonical `CommitProof` payload from the pre-commit head.
pub proof fn build_commit_proof(
    old_head: Map<ObjId, SeqNum>,
    task_id: TaskId,
    writes: Set<ObjId>,
) -> (tracked proof: CommitProof)
    ensures
        proof.task_id == task_id,
        proof.writes == writes,
        forall|obj: ObjId|
            writes.contains(obj) ==> proof.new_versions.contains_key(obj) && proof.new_versions[obj]
                == head_version(old_head, obj).next_spec(),
{
    let ghost new_versions = Map::new(
        |obj: ObjId| writes.contains(obj),
        |obj: ObjId| head_version(old_head, obj).next_spec(),
    );

    assert forall|obj: ObjId| writes.contains(obj) implies new_versions.contains_key(obj)
        && new_versions[obj] == head_version(old_head, obj).next_spec() by {}

    CommitProof { task_id, writes, new_versions }
}

/// Verified wrapper: commit effects and produce a linear `CommitProof`.
///
/// This is the only way to obtain a `CommitProof`.  It wraps the verified
/// `commit_effects` call and packages the result into a linear token that
/// downstream consumers (e.g., `notify_successors`) can require.
pub proof fn commit_and_prove(
    tracked dep_state: &mut DepState,
    tracked permit: TaskPermit,
) -> (tracked proof: CommitProof)
    requires
        all_deps_resolved(*old(dep_state), permit),
        !old(dep_state).completed_tasks.contains(permit.task_id),
        forall|obj: ObjId|
            permit.writes.contains(obj) && old(dep_state).head.contains_key(obj) ==> old(
                dep_state,
            ).head[obj].value < u64::MAX,
    ensures
        proof.task_id == permit.task_id,
        proof.writes == permit.writes,
        dep_state.head == advance_head(old(dep_state).head, permit.writes),
        forall|obj: ObjId|
            permit.writes.contains(obj) ==> proof.new_versions.contains_key(obj)
                && proof.new_versions[obj] == head_version(old(dep_state).head, obj).next_spec(),
        commit_proof_valid(proof, *dep_state),
        dep_state.completed_tasks == old(dep_state).completed_tasks.insert(permit.task_id),
        forall|obj: ObjId|
            permit.writes.contains(obj) ==> dep_state.head.contains_key(obj) && dep_state.head[obj]
                == head_version(old(dep_state).head, obj).next_spec(),
        forall|obj: ObjId|
            !permit.writes.contains(obj) && old(dep_state).head.contains_key(obj)
                ==> dep_state.head.contains_key(obj) && dep_state.head[obj] == old(
                dep_state,
            ).head[obj],
{
    let ghost old_head = dep_state.head;
    let ghost task_id = permit.task_id;
    let ghost writes = permit.writes;

    // Perform the verified commit
    commit_effects(dep_state, permit);

    let tracked proof = build_commit_proof(old_head, task_id, writes);

    assert forall|obj: ObjId| writes.contains(obj) implies dep_state.head.contains_key(obj)
        && dep_state.head[obj] == proof.new_versions[obj] by {}

    proof
}

} // verus!
