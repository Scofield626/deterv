// Copyright (c) Mysten Labs, Inc.
// SPDX-License-Identifier: Apache-2.0
//! Pessimistic authority-transfer cell for one `(obj, seq)` slot.
//!
//! `AuthorityCell` narrows the trusted permit transport boundary from task-level
//! bundle reconstruction to a per-slot shell. The concrete blocking substrate
//! remains the same `Mutex<bool>` + `Condvar` one-shot signal.
//!
//! Current status: this module implements linear `PublishCap` / `TakeCap`
//! tokens, but the cell still does not own a verified
//! `Pending -> Ready(WritePermit) -> Taken` payload state. The concrete wakeup
//! path remains trusted.
use std::sync::Arc;
use std::vec::Vec;

use super::signal::TrustedNotify;
use crate::framework::concurrent_ghost::WritePermit;
use crate::framework::types::*;
use vstd::prelude::*;

verus! {

/// One dependency-resolution slot for the corresponding `(obj, seq)` position.
///
/// Today this is a trusted shell over the blocking substrate, not yet a
/// verified `Pending -> Ready(WritePermit) -> Taken` state machine.
#[verifier::external_body]
pub struct AuthorityCell {
    signal: TrustedNotify,
}

/// One-shot authority to publish the advanced permit into one slot.
pub tracked struct PublishCap {
    ghost slot: (ObjId, SeqNum),
    ghost auth_id: int,
}

/// One-shot authority to wait for and then receive the permit from one slot.
pub tracked struct TakeCap {
    ghost slot: (ObjId, SeqNum),
    ghost auth_id: int,
}

impl PublishCap {
    pub closed spec fn slot(self) -> (ObjId, SeqNum) {
        self.slot
    }

    pub closed spec fn auth_id(self) -> int {
        self.auth_id
    }
}

impl TakeCap {
    pub closed spec fn slot(self) -> (ObjId, SeqNum) {
        self.slot
    }

    pub closed spec fn auth_id(self) -> int {
        self.auth_id
    }
}

pub(crate) closed spec fn issued_publish_cap(slot: (ObjId, SeqNum), auth_id: int) -> PublishCap {
    PublishCap { slot, auth_id }
}

pub(crate) closed spec fn issued_take_cap(slot: (ObjId, SeqNum), auth_id: int) -> TakeCap {
    TakeCap { slot, auth_id }
}

pub(crate) proof fn materialize_issued_publish_cap(
    slot: (ObjId, SeqNum),
    auth_id: int,
) -> (tracked cap: PublishCap)
    ensures
        cap == issued_publish_cap(slot, auth_id),
{
    PublishCap { slot, auth_id }
}

pub(crate) proof fn materialize_issued_take_cap(
    slot: (ObjId, SeqNum),
    auth_id: int,
) -> (tracked cap: TakeCap)
    ensures
        cap == issued_take_cap(slot, auth_id),
{
    TakeCap { slot, auth_id }
}

pub(crate) proof fn lemma_issued_publish_cap_fields(slot: (ObjId, SeqNum), auth_id: int)
    ensures
        issued_publish_cap(slot, auth_id).slot() == slot,
        issued_publish_cap(slot, auth_id).auth_id() == auth_id,
{
}

pub(crate) proof fn lemma_issued_take_cap_fields(slot: (ObjId, SeqNum), auth_id: int)
    ensures
        issued_take_cap(slot, auth_id).slot() == slot,
        issued_take_cap(slot, auth_id).auth_id() == auth_id,
{
}

pub(crate) proof fn lemma_take_cap_extensionality(a: TakeCap, b: TakeCap)
    requires
        a.slot() == b.slot(),
        a.auth_id() == b.auth_id(),
    ensures
        a == b,
{
    assert(a == TakeCap { slot: a.slot(), auth_id: a.auth_id() });
    assert(b == TakeCap { slot: b.slot(), auth_id: b.auth_id() });
}

impl AuthorityCell {
    pub uninterp spec fn slot(&self) -> (ObjId, SeqNum);

    #[verifier::external_body]
    pub fn new(obj: ObjId, seq_num: SeqNum) -> (result: Self)
        ensures
            result.slot() == (obj, seq_num),
    {
        AuthorityCell { signal: TrustedNotify::new(obj, seq_num) }
    }

    #[verifier::external_body]
    pub fn wait(&self) {
        self.signal.wait();
    }

    /// Trusted slot-local authority receive after the task has already waited on
    /// the cell's readiness signal.
    ///
    /// This consumes the one-shot `TakeCap`, so callers cannot take from the
    /// same cell twice through aliasing or choose the `auth_id` at the call
    /// site. The cell still does not expose a verified `Ready(WritePermit)`
    /// payload; the wakeup-to-permit coupling remains part of the trusted shell.
    #[verifier::external_body]
    pub proof fn take_waited_permit(&self, tracked take_cap: TakeCap) -> (tracked permit:
        WritePermit)
        requires
            take_cap.slot() == self.slot(),
        ensures
            permit.wf(),
            permit.obj == self.slot().0,
            permit.auth_id == take_cap.auth_id(),
            permit.version() == self.slot().1,
    {
        panic!("ghost-only waited authority receive")
    }

    /// Trusted slot-local authority publish.
    ///
    /// This consumes the one-shot `PublishCap`, so callers cannot publish to
    /// the same slot twice by convention alone. The permit is still consumed
    /// into a trusted shell rather than a verified cell-owned payload.
    #[verifier::external_body]
    pub fn publish_permit(
        &self,
        Tracked(publish_cap): Tracked<PublishCap>,
        Tracked(permit): Tracked<WritePermit>,
    )
        requires
            publish_cap.slot() == self.slot(),
            publish_cap.auth_id() == permit.auth_id,
            permit.wf(),
            permit.obj == self.slot().0,
            permit.version() == self.slot().1,
    {
        self.signal.notify_one();
    }
}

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
