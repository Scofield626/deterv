//! Dependency signals: an async ghost-token relay and a legacy blocking harness signal.
//! `AuthorityCell` uses `GhostOneShot`; `TrustedNotify` remains for existing harness callers.
use std::sync::{Condvar, Mutex};

use crate::framework::types::*;
use vstd::atomic_ghost::*;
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
struct Wakeup {
    notify: tokio::sync::Notify,
}

impl Wakeup {
    #[verifier::external_body]
    fn new() -> Self {
        Self { notify: tokio::sync::Notify::new() }
    }

    #[verifier::external_body]
    fn signal(&self) {
        self.notify.notify_one();
    }

    #[verifier::external_body]
    async fn wait(&self) {
        self.notify.notified().await ;
    }
}

struct RelayPredicate;

impl<G> AtomicInvariantPredicate<spec_fn(G) -> bool, bool, Option<G>> for RelayPredicate {
    open spec fn atomic_inv(pred: spec_fn(G) -> bool, ready: bool, payload: Option<G>) -> bool {
        &&& ready == payload.is_some()
        &&& payload matches Some(token) ==> pred(token)
    }
}

/// Transfers an owned token through an atomic slot; notifications only wake the consumer.
/// Authority-cell capabilities restrict each cell to one send and one take.
#[verifier::reject_recursive_types(G)]
pub struct GhostOneShot<G> {
    ready: AtomicBool<spec_fn(G) -> bool, Option<G>, RelayPredicate>,
    wakeup: Wakeup,
}

impl<G> GhostOneShot<G> {
    pub closed spec fn pred(&self) -> spec_fn(G) -> bool {
        self.ready.constant()
    }

    #[verifier::type_invariant]
    closed spec fn wf(&self) -> bool {
        self.ready.well_formed()
    }

    pub fn new(Ghost(pred): Ghost<spec_fn(G) -> bool>) -> (result: Self)
        ensures
            result.pred() == pred,
    {
        Self { ready: AtomicBool::new(Ghost(pred), false, Tracked(None)), wakeup: Wakeup::new() }
    }

    pub fn send(&self, Tracked(token): Tracked<G>)
        requires
            (self.pred())(token),
    {
        proof {
            use_type_invariant(self);
        }
        atomic_with_ghost!(self.ready => store(true); ghost payload => {
            payload = Some(token);
        });
        self.wakeup.signal();
    }

    /// Only the successful atomic claim can withdraw the publisher's token.
    fn try_take(&self) -> (result: (bool, Tracked<Option<G>>))
        ensures
            result.0 == result.1@.is_some(),
            result.1@ matches Some(token) ==> (self.pred())(token),
    {
        proof {
            use_type_invariant(self);
        }
        let tracked result;
        let ready =
            atomic_with_ghost!(self.ready => swap(false); ghost payload => {
            result = payload;
            payload = None;
        });
        (ready, Tracked(result))
    }

    #[verifier::exec_allows_no_decreases_clause]
    pub async fn wait(&self) -> (result: Tracked<G>)
        ensures
            (self.pred())(result@),
    {
        loop {
            self.wakeup.wait().await ;
            let (ready, Tracked(payload)) = self.try_take();
            if ready {
                return Tracked(payload.tracked_unwrap());
            }
        }
    }
}

} // verus!
