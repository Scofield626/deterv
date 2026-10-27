//! Trusted wakeups: the Tokio notification used by `AuthorityCell` and a legacy blocking harness signal.
//! `TrustedNotify` remains for existing harness callers.
use std::sync::{Condvar, Mutex};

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

/// Runtime wakeups carry no proof resources or readiness guarantees.
#[verifier::external_body]
pub(super) struct Wakeup {
    notify: tokio::sync::Notify,
}

impl Wakeup {
    #[verifier::external_body]
    pub(super) fn new() -> Self {
        Self { notify: tokio::sync::Notify::new() }
    }

    #[verifier::external_body]
    pub(super) fn signal(&self) {
        self.notify.notify_one();
    }

    #[verifier::external_body]
    pub(super) async fn wait(&self) {
        self.notify.notified().await ;
    }
}

} // verus!
