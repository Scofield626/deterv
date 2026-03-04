// Copyright (c) Mysten Labs, Inc.
// SPDX-License-Identifier: Apache-2.0
//! Token-based commit API wrapper.
//!
//! `TokenizedCommitCtx` holds an instance of `CommitSM` plus its tokens,
//! and provides a `commit_effects` method that calls the state machine's
//! `commit` transition.
use super::sync_sm::CommitSM;
use crate::framework::boundary::advance_head;
use crate::framework::ghost_state::Permit;
use crate::framework::types::*;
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
}

} // verus!
