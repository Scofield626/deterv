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

/// A one-shot **ghost channel**: generalizes [`TrustedNotify`] to carry a single
/// tracked payload `G` across a thread boundary, deposited once by [`send`] and
/// withdrawn once by [`wait`].  The payload must satisfy a fixed predicate
/// [`pred`] chosen at construction; `send` requires it and `wait` ensures it, so
/// the receiver learns the payload's shape without trusting the producer beyond
/// the relay itself.
///
/// `G = AuthorityProtocol::phase` and
/// `pred(p) := p.instance_id() == inst.id() && p.value() is Ready` is the
/// authority-handoff use: the cell's publisher deposits the `Ready` phase token
/// and the taker withdraws it (see `authority_cell.rs`).
///
/// # Trust surface
///
/// `external_body` on [`send`] / [`wait`]: the tracked payload has no exec
/// representation, so the cross-thread move is a proof fiction backed by the
/// Mutex+Condvar happens-before (`send` completes its `notify_one` before `wait`
/// returns).  This is the single relayed-channel trust Option B isolates; it is
/// strictly a one-token relay (no fabrication of payload *content* — content is
/// constrained by `pred`).
#[verifier::external_body]
#[verifier::reject_recursive_types(G)]
pub struct GhostOneShot<G> {
    ready: Mutex<bool>,
    cvar: Condvar,
    // `fn() -> G` keeps `GhostOneShot<G>: Send + Sync` regardless of `G` (the
    // payload is ghost-only; nothing of `G` is materialized at runtime).
    _marker: PhantomData<fn () -> G>,
}

impl<G> GhostOneShot<G> {
    /// The fixed acceptance predicate, chosen at construction.
    pub uninterp spec fn pred(&self) -> spec_fn(G) -> bool;

    /// Create an empty one-shot channel with acceptance predicate `pred`.
    #[verifier::external_body]
    pub fn new(Ghost(pred): Ghost<spec_fn(G) -> bool>) -> (result: Self)
        ensures
            result.pred() == pred,
    {
        GhostOneShot { ready: Mutex::new(false), cvar: Condvar::new(), _marker: PhantomData }
    }

    /// Deposit the payload and wake the receiver.  Consumes `g`; callable once.
    #[verifier::external_body]
    pub fn send(&self, Tracked(g): Tracked<G>)
        requires
            (self.pred())(g),
    {
        let mut guard = self.ready.lock().unwrap();
        *guard = true;
        self.cvar.notify_one();
    }

    /// Block until [`send`] has deposited, then withdraw the payload.
    ///
    /// Withdrawal CONSUMES the readiness flag: at most one `wait` call ever
    /// returns per `send`. A second `wait` (or a concurrent loser) blocks
    /// forever rather than returning — so the minted payload token cannot be
    /// duplicated in any real execution, keeping the one-token-relay ensures
    /// sound under partial correctness (a non-returning call justifies any
    /// postcondition vacuously).
    #[verifier::external_body]
    pub fn wait(&self) -> (result: Tracked<G>)
        ensures
            (self.pred())(result@),
    {
        let mut guard = self.ready.lock().unwrap();
        while !*guard {
            guard = self.cvar.wait(guard).unwrap();
        }
        *guard = false;
        Tracked::assume_new()
    }
}

} // verus!
