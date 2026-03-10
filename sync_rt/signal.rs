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
use vstd::atomic_ghost::{atomic_with_ghost, AtomicBool, AtomicInvariantPredicate};
use vstd::prelude::*;

verus! {

pub assume_specification[ std::hint::spin_loop ]()
;

pub struct SyncNotifyFlagPred {}

impl AtomicInvariantPredicate<(ObjId, SeqNum), bool, ()> for SyncNotifyFlagPred {
    open spec fn atomic_inv(_c: (ObjId, SeqNum), _ready: bool, _g: ()) -> bool {
        true
    }
}

/// A one-shot synchronization primitive: the predecessor task calls
/// [`SyncNotify::notify_one`] after it commits; the successor task calls
/// [`SyncNotify::wait`] to block until that signal arrives.
pub struct SyncNotify {
    flag: AtomicBool<(ObjId, SeqNum), (), SyncNotifyFlagPred>,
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

    pub fn new(obj: ObjId, seq_num: SeqNum) -> (result: Self)
        ensures
            result.slot() == (obj, seq_num),
    {
        SyncNotify { flag: AtomicBool::new(Ghost((obj, seq_num)), false, Tracked(())) }
    }

    pub fn notify_one(&self) {
        proof {
            use_type_invariant(self);
        }
        atomic_with_ghost!(&self.flag => store(true); ghost g => {
            g = ();
        });
    }

    #[verifier::exec_allows_no_decreases_clause]
    pub fn wait(&self) {
        proof {
            use_type_invariant(self);
        }
        loop
            invariant
                self.wf(),
        {
            let ready =
                atomic_with_ghost!(&self.flag => load(); ghost g => {
                let tracked _current_g = g;
                g = ();
            });
            if ready {
                break ;
            }
            hint::spin_loop();
        }
    }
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

} // verus!
