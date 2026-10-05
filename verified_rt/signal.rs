//! Dependency signals: an async ghost-token relay and a legacy blocking harness signal.
//! `AuthorityCell` uses `GhostOneShot`; `TrustedNotify` remains for existing harness callers.
use std::marker::PhantomData;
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

/// A trusted async relay for one tracked payload satisfying a fixed predicate.
/// `Notify` retains one permit and consumes it on successful `notified().await`.
/// Authority-cell capabilities restrict each instance to one send and one take.
/// Cancelling a wait does not produce a tracked payload or completion evidence.
#[verifier::external_body]
#[verifier::reject_recursive_types(G)]
pub struct GhostOneShot<G> {
    notify: tokio::sync::Notify,
    _marker: PhantomData<fn () -> G>,
}

impl<G> GhostOneShot<G> {
    pub uninterp spec fn pred(&self) -> spec_fn(G) -> bool;

    #[verifier::external_body]
    pub fn new(Ghost(pred): Ghost<spec_fn(G) -> bool>) -> (result: Self)
        ensures
            result.pred() == pred,
    {
        GhostOneShot { notify: tokio::sync::Notify::new(), _marker: PhantomData }
    }

    #[verifier::external_body]
    pub fn send(&self, Tracked(g): Tracked<G>)
        requires
            (self.pred())(g),
    {
        self.notify.notify_one();
    }

    /// Transport a token only after consuming the sender's notification permit.
    #[verifier::external_body]
    pub async fn wait(&self) -> (result: Tracked<G>)
        ensures
            (self.pred())(result@),
    {
        self.notify.notified().await ;
        Tracked::assume_new()
    }
}

} // verus!
