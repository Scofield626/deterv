// Copyright (c) Mysten Labs, Inc.
// SPDX-License-Identifier: Apache-2.0
//! Token-based commit API wrapper.
//!
//! `TokenizedCommitCtx` holds an instance of `CommitSM` plus its tokens,
//! and provides a `commit_effects` method that calls the state machine's
//! `commit` transition.
use super::sync_sm::CommitSM;
use crate::framework::boundary::{advance_head, head_version};
use crate::framework::ghost_state::Permit;
use crate::framework::types::*;
use crate::sync::pessimistic::protocol::{commit_proof_valid, CommitProof};
use vstd::map::Map;
use vstd::prelude::*;
use vstd::set::Set;

verus! {

/// Wrapper holding a CommitSM instance and its tokens.
///
/// External callers cannot bypass `commit_effects` because the raw
/// `CommitSM` types live in a `pub(crate)` module (`sync_sm`), making
/// direct construction and transition calls impossible from outside the crate.
pub struct TokenizedCommitCtx {
    pub inst: Tracked<CommitSM::Instance>,
    pub head_tok: Tracked<CommitSM::head>,
    pub completed_tasks_tok: Tracked<CommitSM::completed_tasks>,
}

impl TokenizedCommitCtx {
    /// Token coherence: all tokens belong to the same instance.
    pub open spec fn token_coherent(&self) -> bool {
        &&& self.head_tok@.instance_id() == self.inst@.id()
        &&& self.completed_tasks_tok@.instance_id() == self.inst@.id()
    }

    /// The head map as viewed through the token.
    pub open spec fn head_view(&self) -> Map<ObjId, SeqNum> {
        self.head_tok@.value()
    }

    /// The completed tasks as viewed through the token.
    pub open spec fn completed_tasks_view(&self) -> Set<TaskId> {
        self.completed_tasks_tok@.value()
    }

    /// Commit effects via tokenized state machine transition.
    ///
    /// Consumes a linear `Permit` and checks all dependencies are resolved
    /// against the current head view, mirroring the framework boundary contract.
    pub proof fn commit_effects(tracked &mut self, tracked permit: Permit)
        requires
            old(self).token_coherent(),
            !old(self).completed_tasks_view().contains(permit.task_id),
            forall|obj: ObjId|
                permit.deps.contains_key(obj) ==> old(self).head_view().contains_key(obj)
                    && permit.deps[obj].value <= old(self).head_view()[obj].value,
            forall|obj: ObjId|
                permit.writes.contains(obj) && old(self).head_view().contains_key(obj) ==> old(
                    self,
                ).head_view()[obj].value < u64::MAX,
        ensures
            self.token_coherent(),
            self.head_view() == advance_head(old(self).head_view(), permit.writes),
            self.completed_tasks_view() == old(self).completed_tasks_view().insert(permit.task_id),
    {
        self.inst.borrow().commit(
            permit.task_id,
            permit.writes,
            &mut self.head_tok.borrow_mut(),
            &mut self.completed_tasks_tok.borrow_mut(),
        );
    }

    /// Commit effects and produce a linear `CommitProof`.
    ///
    /// Wraps `commit_effects` and packages the result into a `CommitProof`
    /// token, mirroring `sync/pessimistic/protocol.rs::commit_and_prove`.
    /// Possessing the returned `CommitProof` is structural evidence that
    /// the commit has occurred, enforcing commit-before-signal ordering.
    pub proof fn commit_and_prove(tracked &mut self, tracked permit: Permit) -> (tracked proof:
        CommitProof)
        requires
            old(self).token_coherent(),
            !old(self).completed_tasks_view().contains(permit.task_id),
            forall|obj: ObjId|
                permit.deps.contains_key(obj) ==> old(self).head_view().contains_key(obj)
                    && permit.deps[obj].value <= old(self).head_view()[obj].value,
            forall|obj: ObjId|
                permit.writes.contains(obj) && old(self).head_view().contains_key(obj) ==> old(
                    self,
                ).head_view()[obj].value < u64::MAX,
        ensures
            self.token_coherent(),
            self.head_view() == advance_head(old(self).head_view(), permit.writes),
            self.completed_tasks_view() == old(self).completed_tasks_view().insert(permit.task_id),
            proof.task_id == permit.task_id,
            proof.writes == permit.writes,
            forall|obj: ObjId|
                permit.writes.contains(obj) ==> proof.new_versions.contains_key(obj)
                    && proof.new_versions[obj] == head_version(
                    old(self).head_view(),
                    obj,
                ).next_spec(),
    {
        let ghost old_head = self.head_view();
        let ghost task_id = permit.task_id;
        let ghost writes = permit.writes;

        // Perform the tokenized commit
        self.commit_effects(permit);

        // Build the new_versions map
        let ghost new_versions = Map::new(
            |obj: ObjId| writes.contains(obj),
            |obj: ObjId| head_version(old_head, obj).next_spec(),
        );

        // Prove new_versions matches head_view for written objects
        assert forall|obj: ObjId| writes.contains(obj) implies new_versions.contains_key(obj)
            && new_versions[obj] == head_version(old_head, obj).next_spec() by {}

        assert forall|obj: ObjId| writes.contains(obj) implies self.head_view().contains_key(obj)
            && self.head_view()[obj] == new_versions[obj] by {}

        let tracked proof = CommitProof {
            task_id: task_id,
            writes: writes,
            new_versions: new_versions,
        };

        proof
    }
}

} // verus!
