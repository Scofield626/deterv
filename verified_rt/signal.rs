// Copyright (c) Mysten Labs, Inc.
// SPDX-License-Identifier: Apache-2.0
//! Synchronous one-shot signal for inter-task dependency synchronization.
//!
//! `TrustedNotify` is a blocking one-shot primitive replacing `tokio::sync::Notify`.
//! Each instance is created once, signaled once by the predecessor task after
//! commit, and waited on once by the successor task.
//!
//! The implementation uses `Mutex<bool>` + `Condvar` for parking instead of
//! spin-waiting, so waiting threads do not burn CPU.
use std::sync::{Arc, Condvar, Mutex};
use std::vec::Vec;

use crate::framework::concurrent_ghost::WritePermit;
use crate::framework::types::*;
use vstd::prelude::*;

verus! {

/// A one-shot synchronization primitive: the predecessor task calls
/// [`TrustedNotify::notify_one`] after it commits; the successor task calls
/// [`TrustedNotify::wait`] to block until that signal arrives.
///
/// Internally backed by a `Mutex<bool>` + `Condvar` pair (trusted substrate).
#[verifier::external_body]
pub struct TrustedNotify {
    ready: Mutex<bool>,
    cvar: Condvar,
}

impl TrustedNotify {
    pub uninterp spec fn slot(&self) -> (ObjId, SeqNum);

    #[verifier::external_body]
    pub fn new(obj: ObjId, seq_num: SeqNum) -> (result: Self)
        ensures
            result.slot() == (obj, seq_num),
    {
        TrustedNotify { ready: Mutex::new(false), cvar: Condvar::new() }
    }

    #[verifier::external_body]
    pub fn notify_one(&self) {
        let mut guard = self.ready.lock().unwrap();
        *guard = true;
        self.cvar.notify_one();
    }

    #[verifier::external_body]
    pub fn wait(&self) {
        let mut guard = self.ready.lock().unwrap();
        while !*guard {
            guard = self.cvar.wait(guard).unwrap();
        }
    }
}

/// Trusted ghost handoff for a predecessor's advanced write permit.
///
/// **TCB justification:** The signal channel (`TrustedNotify`) carries no ghost
/// tokens — it is a plain `Mutex<bool>` + `Condvar` pair.  The soundness
/// argument is that `wait()` returns only after the predecessor called
/// `notify_one()`, which happens *after* the predecessor's `commit_one`
/// advanced the write permit.  The `Condvar::wait`/`notify_one` pair establishes
/// a happens-before edge that guarantees the write permit at `expected_version`
/// exists when the successor observes the signal.
///
/// **Path to reduce TCB:** Model the signal as an
/// `AtomicInvariant<Option<WritePermit>>` so that `notify_one` deposits the
/// write permit and `wait` withdraws it, turning the ghost handoff into a
/// verified ownership transfer.
#[verifier::external_body]
pub proof fn receive_predecessor_permit(
    obj: ObjId,
    auth_id: int,
    expected_version: SeqNum,
) -> (tracked ghost_var: WritePermit)
    ensures
        ghost_var.wf(),
        ghost_var.obj == obj,
        ghost_var.auth_id == auth_id,
        ghost_var.version() == expected_version,
{
    panic!("ghost-only trusted write permit handoff")
}

pub fn wait_on_prior_handles_untyped(handles: &Vec<Arc<TrustedNotify>>) {
    let mut i = 0usize;
    while i < handles.len()
        decreases handles.len() - i,
    {
        let handle = &handles[i];
        handle.wait();
        i += 1;
    }
}

pub fn notify_successors_untyped(handles: &Vec<Arc<TrustedNotify>>) {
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
