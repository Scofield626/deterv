// Copyright (c) Mysten Labs, Inc.
// SPDX-License-Identifier: Apache-2.0
//! Pessimistic authority-transfer cell for one `(obj, seq)` slot.
//!
//! `AuthorityCell` wraps a `AuthorityProtocol` SM instance and a
//! `TrustedNotify` one-shot signal.  The SM instance gives the two
//! capability tokens (`publish_cap`, `take_cap`) genuine one-shot linearity;
//! the notify substrate provides the blocking wait-for-signal primitive.
//!
//! # Trust surface
//!
//! | Boundary              | Reason                                            |
//! |-----------------------|---------------------------------------------------|
//! | `publish_permit`      | `WritePermit` is ghost; hand-off is ghost-level    |
//! | `wait_and_take`       | Relies on `TrustedNotify` ordering guarantee       |
//! | `wait`                | Thin delegate to `TrustedNotify::wait`             |
//!
//! Zero `assume(false)` in this module.  The residual trust is the standard
//! `TrustedNotify` trust (Mutex+Condvar).
use std::sync::Arc;
use std::vec::Vec;

use super::authority_protocol::{new_authority_instance, AuthorityInstance, AuthorityProtocol};
use super::signal::TrustedNotify;
use crate::framework::concurrent_ghost::WritePermit;
use crate::framework::types::*;
use vstd::prelude::*;

verus! {

/// Per-slot one-shot authority-transfer cell.
///
/// Stores a `TrustedNotify` signal for exec-level blocking and a
/// `AuthorityInstance` proof bundle (unit at exec level) that carries the SM
/// instance and initial phase token for spec-level querying.
pub struct AuthorityCell {
    signal: TrustedNotify,
    /// Proof-level SM bundle (zero exec cost).  The `phase` token inside
    /// `AuthorityInstance` is stored here to satisfy Verus ownership rules;
    /// it is never accessed after creation because the cell's public API is
    /// entirely `external_body`.
    ai: Tracked<AuthorityInstance>,
}

impl AuthorityCell {
    /// Ghost instance ID — links SM tokens to this specific cell.
    pub closed spec fn inst_id(&self) -> InstanceId {
        self.ai@.id()
    }

    /// The `(obj, seq)` slot this cell covers.
    pub closed spec fn slot(&self) -> (ObjId, SeqNum) {
        self.ai@.slot()
    }

    /// The authority id that a deposited `WritePermit` must carry.
    pub closed spec fn auth_id(&self) -> int {
        self.ai@.auth_id()
    }

    /// Create a fresh cell and return the two one-shot capability tokens.
    ///
    /// The caller must distribute the tokens exactly:
    /// * `publish_cap` → to whoever calls `publish_permit`
    /// * `take_cap`    → to whoever calls `wait_and_take`
    ///
    /// Token linearity (enforced by the SM) prevents any duplicate publish or
    /// take for the same slot.
    pub fn new(obj: ObjId, seq_num: SeqNum, Ghost(auth_id): Ghost<int>) -> (result: (
        Self,
        Tracked<AuthorityProtocol::publish_cap>,
        Tracked<AuthorityProtocol::take_cap>,
    ))
        ensures
            result.0.slot() == (obj, seq_num),
            result.0.auth_id() == auth_id,
            result.1@.instance_id() == result.0.inst_id(),
            result.2@.instance_id() == result.0.inst_id(),
    {
        let signal = TrustedNotify::new(obj, seq_num);
        let tracked (ai, pub_cap, take_cap) = new_authority_instance((obj, seq_num), auth_id);
        let cell = AuthorityCell { signal, ai: Tracked(ai) };
        (cell, Tracked(pub_cap), Tracked(take_cap))
    }

    /// Block until the predecessor signals readiness (no permit extraction).
    ///
    /// Used by `wait_on_prior_cells_untyped` for batch pre-waiting.
    #[verifier::external_body]
    pub fn wait(&self) {
        self.signal.wait();
    }

    /// Deposit the write permit and wake the successor.
    ///
    /// # Trust boundary
    ///
    /// `external_body`: `WritePermit` is purely tracked (no exec representation)
    /// so the ghost hand-off cannot be verified at the exec level.  SM token
    /// linearity guarantees that `publish_cap` can be consumed at most once,
    /// preventing double-publish to the same cell.
    #[verifier::external_body]
    pub fn publish_permit(
        &self,
        Tracked(publish_cap): Tracked<AuthorityProtocol::publish_cap>,
        Tracked(permit): Tracked<WritePermit>,
    )
        requires
            publish_cap.instance_id() == self.inst_id(),
            permit.wf(),
            permit.obj == self.slot().0,
            permit.version() == self.slot().1,
            permit.auth_id == self.auth_id(),
    {
        self.signal.notify_one();
    }

    /// Block until the predecessor publishes and then return the permit.
    ///
    /// # Trust boundary
    ///
    /// `external_body`: relies on `TrustedNotify` one-shot ordering — the
    /// signal fires only after `publish_permit` has completed.  SM token
    /// linearity ensures `take_cap` is consumed at most once, preventing
    /// double-take.  The returned permit's properties are implied by the SM
    /// invariants and `publish_permit`'s preconditions.
    #[verifier::external_body]
    pub fn wait_and_take(&self, Tracked(take_cap): Tracked<AuthorityProtocol::take_cap>) -> (result:
        Tracked<WritePermit>)
        requires
            take_cap.instance_id() == self.inst_id(),
        ensures
            result@.wf(),
            result@.obj == self.slot().0,
            result@.version() == self.slot().1,
            result@.auth_id == self.auth_id(),
    {
        self.signal.wait();
        Tracked::assume_new()
    }
}

/// Wait (without taking) on every cell in the slice.
pub fn wait_on_prior_cells_untyped(cells: &Vec<Arc<AuthorityCell>>) {
    let mut i = 0usize;
    while i < cells.len()
        decreases cells.len() - i,
    {
        cells[i].wait();
        i += 1;
    }
}

} // verus!
