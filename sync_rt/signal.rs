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
use crate::sync_rt::vdc::{SyncRtSignalWitnessBatch, SyncRtWaitWitnessBatch, WaitWitness};
use vstd::atomic_ghost::{atomic_with_ghost, AtomicBool, AtomicInvariantPredicate};
use vstd::prelude::*;

verus! {

pub assume_specification[ std::hint::spin_loop ]()
;

pub struct SyncNotifyFlagPred {}

impl AtomicInvariantPredicate<(), bool, ()> for SyncNotifyFlagPred {
    open spec fn atomic_inv(_c: (), _ready: bool, _g: ()) -> bool {
        true
    }
}

/// A one-shot synchronization primitive: the predecessor task calls
/// [`SyncNotify::notify_one`] after it commits; the successor task calls
/// [`SyncNotify::wait`] to block until that signal arrives.
pub struct SyncNotify {
    flag: AtomicBool<(), (), SyncNotifyFlagPred>,
}

impl SyncNotify {
    #[verifier::type_invariant]
    spec fn wf(&self) -> bool {
        self.flag.well_formed()
    }
}

impl SyncNotify {
    /// Create a new, un-signaled notify.
    pub fn new() -> (result: Self) {
        SyncNotify { flag: AtomicBool::new(Ghost(()), false, Tracked(())) }
    }

    /// Signal the successor: stores `true`.
    pub fn notify_one(&self) {
        proof {
            use_type_invariant(self);
        }
        atomic_with_ghost!(&self.flag => store(true); ghost _g => {});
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
            let ready = atomic_with_ghost!(&self.flag => load(); ghost _g => {});
            if ready {
                break ;
            }
            hint::spin_loop();
        }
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
    handles: &Vec<Arc<SyncNotify>>,
    Tracked(wait_batch): Tracked<SyncRtWaitWitnessBatch>,
) {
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
    handles: &Vec<Arc<SyncNotify>>,
    Tracked(signal_batch): Tracked<SyncRtSignalWitnessBatch>,
) {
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
