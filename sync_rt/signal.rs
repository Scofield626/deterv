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
use vstd::map::Map;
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

/// Worker-facing batch of per-slot signal facts observed during waiting.
pub tracked struct SyncRtSignaledFactBatch {
    pub ghost signaled_facts: Map<ObjId, SignaledSlotFact>,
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

/// The observed signal facts exactly match one wait batch.
pub open spec fn signaled_facts_match_wait_batch(
    signaled_facts: Map<ObjId, SignaledSlotFact>,
    wait_witnesses: Map<ObjId, WaitWitness>,
) -> bool {
    &&& signaled_facts.dom() =~= wait_witnesses.dom()
    &&& forall|obj: ObjId|
        signaled_facts.dom().contains(obj) ==> signal_fact_matches_slot(
            signaled_facts[obj],
            (obj, wait_witnesses[obj].ver),
        )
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
    pub fn wait_with_signal_fact(&self) -> (fact: Ghost<SignaledSlotFact>)
        ensures
            signal_fact_matches_slot(fact@, self.slot()),
    {
        proof {
            use_type_invariant(self);
        }
        let ghost mut returned_fact = SignaledSlotFact { obj: self.slot().0, ver: self.slot().1 };
        loop
            invariant
                self.wf(),
                signal_fact_matches_slot(returned_fact, self.slot()),
        {
            let ghost slot = self.slot();
            let ghost mut loaded_fact = Option::<SignaledSlotFact>::None;
            let ready =
                atomic_with_ghost!(&self.flag => load(); ghost g => {
                let tracked current_g = g;
                match current_g {
                    Option::Some(tok) => {
                        let ghost current_fact = signal_token_view(tok);
                        assert(signal_fact_matches_slot(current_fact, slot));
                        loaded_fact = Some(current_fact);
                        g = Option::Some(tok);
                    },
                    Option::None => {
                        loaded_fact = None;
                        g = Option::None;
                    },
                }
            });
            if ready {
                proof {
                    assert(loaded_fact is Some);
                    assert(signal_fact_matches_slot(loaded_fact->Some_0, slot));
                    returned_fact = loaded_fact->Some_0;
                }
                break ;
            }
            hint::spin_loop();
        }
        proof {
            assert(signal_fact_matches_slot(returned_fact, self.slot()));
        }
        Ghost(returned_fact)
    }

    /// Block until the predecessor calls `notify_one`.
    #[verifier::exec_allows_no_decreases_clause]
    pub fn wait(&self) {
        let Ghost(_fact) = self.wait_with_signal_fact();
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
/// the corresponding per-slot signal fact is resolved in the ghost state.
#[verifier::external_body]
pub proof fn await_one_signal_fact_proof(signal_fact: SignaledSlotFact, dep_state: &DepState)
    ensures
        resolved(*dep_state, signal_fact.obj, signal_fact.ver),
{
}

/// If a batch of observed signal facts is already known resolved, then the
/// corresponding wait batch is resolved as well.
pub proof fn lemma_signaled_facts_resolve_wait_batch(
    signaled_facts: Map<ObjId, SignaledSlotFact>,
    wait_witnesses: Map<ObjId, WaitWitness>,
    dep_state: &DepState,
)
    requires
        signaled_facts_match_wait_batch(signaled_facts, wait_witnesses),
        forall|obj: ObjId|
            signaled_facts.dom().contains(obj) ==> resolved(
                *dep_state,
                signaled_facts[obj].obj,
                signaled_facts[obj].ver,
            ),
    ensures
        forall|obj: ObjId|
            wait_witnesses.dom().contains(obj) ==> resolved(
                *dep_state,
                obj,
                wait_witnesses[obj].ver,
            ),
{
    assert forall|obj: ObjId| wait_witnesses.dom().contains(obj) implies resolved(
        *dep_state,
        obj,
        wait_witnesses[obj].ver,
    ) by {
        assert(signaled_facts.dom().contains(obj));
        assert(signal_fact_matches_slot(signaled_facts[obj], (obj, wait_witnesses[obj].ver)));
        assert(signaled_facts[obj].obj == obj);
        assert(signaled_facts[obj].ver == wait_witnesses[obj].ver);
        assert(resolved(*dep_state, signaled_facts[obj].obj, signaled_facts[obj].ver));
    }
}

/// Batch-level trusted bridge phrased over observed signal facts rather than
/// raw wait witnesses.
pub proof fn await_signaled_fact_batch_proof(
    signaled_batch: &SyncRtSignaledFactBatch,
    wait_batch: &SyncRtWaitWitnessBatch,
    dep_state: &DepState,
)
    requires
        signaled_facts_match_wait_batch(signaled_batch.signaled_facts, wait_batch.wait_witnesses),
    ensures
        forall|obj: ObjId|
            wait_batch.wait_witnesses.dom().contains(obj) ==> resolved(
                *dep_state,
                obj,
                wait_batch.wait_witnesses[obj].ver,
            ),
{
    assert forall|obj: ObjId| signaled_batch.signaled_facts.dom().contains(obj) implies resolved(
        *dep_state,
        signaled_batch.signaled_facts[obj].obj,
        signaled_batch.signaled_facts[obj].ver,
    ) by {
        await_one_signal_fact_proof(signaled_batch.signaled_facts[obj], dep_state);
    }
    lemma_signaled_facts_resolve_wait_batch(
        signaled_batch.signaled_facts,
        wait_batch.wait_witnesses,
        dep_state,
    );
}

/// Build the canonical signal-fact batch corresponding to a wait batch.
pub proof fn signaled_fact_batch_from_wait_batch(
    wait_batch: &SyncRtWaitWitnessBatch,
) -> (tracked batch: SyncRtSignaledFactBatch)
    ensures
        signaled_facts_match_wait_batch(batch.signaled_facts, wait_batch.wait_witnesses),
{
    let ghost signaled_facts = Map::new(
        |obj: ObjId| wait_batch.wait_witnesses.dom().contains(obj),
        |obj: ObjId| SignaledSlotFact { obj: obj, ver: wait_batch.wait_witnesses[obj].ver },
    );
    let tracked batch = SyncRtSignaledFactBatch { signaled_facts: signaled_facts };
    assert(signaled_facts_match_wait_batch(batch.signaled_facts, wait_batch.wait_witnesses));
    batch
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
) -> (signaled_batch: Tracked<SyncRtSignaledFactBatch>)
    requires
        handles.len() == prior_slots.len(),
        forall|i: int| 0 <= i < handles.len() ==> handles[i].slot() == prior_slots[i],
        wait_slots_match_batch(prior_slots@, wait_batch.wait_witnesses),
    ensures
        signaled_facts_match_wait_batch(signaled_batch@.signaled_facts, wait_batch.wait_witnesses),
{
    let ghost wait_witnesses = wait_batch.wait_witnesses;
    let mut i = 0usize;
    while i < handles.len()
        invariant
            handles.len() == prior_slots.len(),
            forall|j: int| 0 <= j < handles.len() ==> handles[j].slot() == prior_slots[j],
            wait_slots_match_batch(prior_slots@, wait_witnesses),
        decreases handles.len() - i,
    {
        let handle = &handles[i];
        let Ghost(fact) = handle.wait_with_signal_fact();
        proof {
            assert(0 <= i as int);
            assert(i < handles.len());
            assert(i < prior_slots.len());
            assert(signal_fact_matches_slot(fact, handle.slot()));
            assert(handle.slot() == prior_slots[i as int]);
            assert(wait_witnesses.contains_key(prior_slots[i as int].0));
            assert(wait_witnesses[prior_slots[i as int].0].obj == prior_slots[i as int].0);
            assert(wait_witnesses[prior_slots[i as int].0].ver == prior_slots[i as int].1);
            assert(signal_fact_matches_slot(
                fact,
                (prior_slots[i as int].0, wait_witnesses[prior_slots[i as int].0].ver),
            ));
        }
        i += 1;
    }
    let ghost signaled_facts = Map::new(
        |obj: ObjId| wait_witnesses.dom().contains(obj),
        |obj: ObjId| SignaledSlotFact { obj: obj, ver: wait_witnesses[obj].ver },
    );
    let tracked signaled_batch = SyncRtSignaledFactBatch { signaled_facts: signaled_facts };
    proof {
        assert(signaled_facts_match_wait_batch(signaled_batch.signaled_facts, wait_witnesses));
    }
    Tracked(signaled_batch)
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
