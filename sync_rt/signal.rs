// Copyright (c) Mysten Labs, Inc.
// SPDX-License-Identifier: Apache-2.0
//! Synchronous one-shot signal for inter-task dependency synchronization.
//!
//! `SyncNotify` is a spin-wait primitive replacing `tokio::sync::Notify`.
//! Each instance is created once, signaled once by the predecessor task after
//! commit, and waited on once by the successor task.
use std::hint;
use std::sync::Arc;
use std::vec::Vec;

use crate::framework::ghost_state::{all_deps_resolved, resolved, DepState, Permit};
use crate::framework::types::*;
use crate::sync::pessimistic::protocol::CommitProof;
use crate::sync_rt::vdc::{
    signal_slots_match_batch, wait_slots_match_batch, SyncRtSignalWitnessBatch,
    SyncRtWaitWitnessBatch, WaitWitness,
};
use vstd::atomic_ghost::{atomic_with_ghost, AtomicBool, AtomicInvariantPredicate};
use vstd::prelude::*;

verus! {

pub assume_specification[ std::hint::spin_loop ]()
;

/// Pure read-only view of a signaled slot.
pub ghost struct SignaledSlotFact {
    pub ghost obj: ObjId,
    pub ghost ver: SeqNum,
}

/// Token stored inside the `SyncNotify` atomic invariant once the slot has
/// been signaled.
pub tracked struct SignaledSlotToken {
    pub ghost obj: ObjId,
    pub ghost ver: SeqNum,
}

pub open spec fn signal_token_view(token: SignaledSlotToken) -> SignaledSlotFact {
    SignaledSlotFact { obj: token.obj, ver: token.ver }
}

pub open spec fn signal_fact_matches_slot(fact: SignaledSlotFact, slot: (ObjId, SeqNum)) -> bool {
    &&& fact.obj == slot.0
    &&& fact.ver == slot.1
}

pub open spec fn signal_token_matches_slot(
    token: SignaledSlotToken,
    slot: (ObjId, SeqNum),
) -> bool {
    signal_fact_matches_slot(signal_token_view(token), slot)
}

pub struct SyncNotifyFlagPred {}

impl AtomicInvariantPredicate<
    (ObjId, SeqNum),
    bool,
    Option<SignaledSlotToken>,
> for SyncNotifyFlagPred {
    open spec fn atomic_inv(c: (ObjId, SeqNum), ready: bool, g: Option<SignaledSlotToken>) -> bool {
        if ready {
            &&& g is Some
            &&& signal_token_matches_slot(g->Some_0, c)
        } else {
            g is None
        }
    }
}

/// A one-shot synchronization primitive: the predecessor task calls
/// [`SyncNotify::notify_one`] after it commits; the successor task calls
/// [`SyncNotify::wait`] to block until that signal arrives.
pub struct SyncNotify {
    flag: AtomicBool<(ObjId, SeqNum), Option<SignaledSlotToken>, SyncNotifyFlagPred>,
}

impl SyncNotify {
    #[verifier::type_invariant]
    spec fn wf(&self) -> bool {
        self.flag.well_formed()
    }
}

impl SyncNotify {
    pub closed spec fn slot(&self) -> (ObjId, SeqNum) {
        self.flag.constant()
    }

    /// Create a new, un-signaled notify.
    pub fn new(obj: ObjId, seq_num: SeqNum) -> (result: Self)
        ensures
            result.slot() == (obj, seq_num),
    {
        SyncNotify { flag: AtomicBool::new(Ghost((obj, seq_num)), false, Tracked(None)) }
    }

    /// Signal the successor: stores `true` and deposits the matching persistent
    /// per-slot proof fact into the atomic invariant.
    pub fn notify_one(&self) {
        proof {
            use_type_invariant(self);
        }
        let ghost slot = self.slot();
        atomic_with_ghost!(&self.flag => store(true); ghost g => {
            g = Some(SignaledSlotToken { obj: slot.0, ver: slot.1 });
        });
    }

    /// Block until the predecessor calls `notify_one`.
    #[verifier::exec_allows_no_decreases_clause]
    pub fn wait(&self) {
        proof {
            use_type_invariant(self);
        }
        loop
            invariant
                self.wf(),
        {
            let ghost slot = self.slot();
            let ready =
                atomic_with_ghost!(&self.flag => load(); ghost g => {
                let tracked current_g = g;
                match current_g {
                    Option::Some(tok) => {
                        assert(signal_token_matches_slot(tok, slot));
                        g = Option::Some(tok);
                    },
                    Option::None => {
                        g = Option::None;
                    },
                }
            });
            if ready {
                break ;
            }
            hint::spin_loop();
        }
    }

    /// Proof-side reader for the current persistent signal fact stored in the
    /// atomic invariant. This is the local "guard-like" API that future P9
    /// work can build on.
    pub fn inspect_signal_state(&self) -> (res: (Ghost<bool>, Ghost<Option<SignaledSlotFact>>))
        ensures
            res.0@ ==> res.1@ is Some,
            !res.0@ ==> res.1@ is None,
            res.1@ is Some ==> signal_fact_matches_slot(res.1@->Some_0, self.slot()),
    {
        proof {
            use_type_invariant(self);
        }
        let ghost mut ready = false;
        let ghost mut fact = Option::<SignaledSlotFact>::None;
        let ghost slot = self.slot();
        atomic_with_ghost!(
            &self.flag => no_op();
            update prev -> next;
            returning ret;
            ghost g => {
                assert(prev == next);
                assert(ret == prev);
                ready = prev;
                let tracked current_g = g;
                match current_g {
                    Option::Some(tok) => {
                        let ghost current_fact = signal_token_view(tok);
                        assert(signal_fact_matches_slot(current_fact, slot));
                        fact = Some(current_fact);
                        g = Option::Some(tok);
                    },
                    Option::None => {
                        fact = None;
                        g = Option::None;
                    },
                }
            }
        );
        (Ghost(ready), Ghost(fact))
    }
}

/// Local trusted bridge: if the exec wait returned for this dependency,
/// the corresponding ghost dependency is resolved.
#[verifier::external_body]
pub proof fn await_one_witness_proof(wait_witness: WaitWitness, dep_state: &DepState)
    ensures
        resolved(*dep_state, wait_witness.obj, wait_witness.ver),
{
}

/// Verified fold: if each permit dependency is established as resolved,
/// then the permit as a whole satisfies `all_deps_resolved`.
pub proof fn lemma_resolved_deps_imply_all_deps_resolved(permit: &Permit, dep_state: &DepState)
    requires
        forall|obj: ObjId|
            permit.deps.contains_key(obj) ==> resolved(*dep_state, obj, permit.deps[obj]),
    ensures
        all_deps_resolved(*dep_state, *permit),
{
}

/// Plain exec wait loop for the non-proof-carrying path.
pub fn wait_on_prior_handles_untyped(handles: &Vec<Arc<SyncNotify>>) {
    let mut i = 0usize;
    while i < handles.len()
        decreases handles.len() - i,
    {
        let handle = &handles[i];
        handle.wait();
        i += 1;
    }
}

/// Exec wait loop for the proof-carrying worker path.
pub fn wait_on_prior_handles(
    prior_slots: &Vec<(ObjId, SeqNum)>,
    handles: &Vec<Arc<SyncNotify>>,
    Tracked(wait_batch): Tracked<SyncRtWaitWitnessBatch>,
)
    requires
        handles.len() == prior_slots.len(),
        forall|i: int| 0 <= i < handles.len() ==> handles[i].slot() == prior_slots[i],
        wait_slots_match_batch(prior_slots@, wait_batch.wait_witnesses),
{
    let tracked _wait_batch = wait_batch;
    let mut i = 0usize;
    while i < handles.len()
        decreases handles.len() - i,
    {
        let handle = &handles[i];
        handle.wait();
        i += 1;
    }
}

/// Structural commit-before-signal: signal a batch of `SyncNotify` handles,
/// requiring a `CommitProof` to enforce that the commit happened first.
pub fn notify_successors(handles: &Vec<Arc<SyncNotify>>, tracked _proof: CommitProof) {
    let mut i = 0usize;
    while i < handles.len()
        decreases handles.len() - i,
    {
        let handle = &handles[i];
        handle.notify_one();
        i += 1;
    }
}

/// Plain exec notify loop for the non-proof-carrying path.
pub fn notify_successors_untyped(handles: &Vec<Arc<SyncNotify>>) {
    let mut i = 0usize;
    while i < handles.len()
        decreases handles.len() - i,
    {
        let handle = &handles[i];
        handle.notify_one();
        i += 1;
    }
}

/// Exec notify loop carrying the signal obligations fixed at registration time.
pub fn notify_successors_for_signal_batch(
    next_slots: &Vec<(ObjId, SeqNum)>,
    handles: &Vec<Arc<SyncNotify>>,
    Tracked(signal_batch): Tracked<SyncRtSignalWitnessBatch>,
)
    requires
        handles.len() == next_slots.len(),
        forall|i: int| 0 <= i < handles.len() ==> handles[i].slot() == next_slots[i],
        signal_slots_match_batch(next_slots@, signal_batch.signal_obligations),
{
    let tracked _signal_batch = signal_batch;
    let mut i = 0usize;
    while i < handles.len()
        decreases handles.len() - i,
    {
        let handle = &handles[i];
        handle.notify_one();
        i += 1;
    }
}

} // verus!
