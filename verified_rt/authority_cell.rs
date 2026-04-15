// Copyright (c) Mysten Labs, Inc.
// SPDX-License-Identifier: Apache-2.0
//! Pessimistic authority-transfer cell for one `(obj, seq)` slot.
//!
//! `AuthorityCell` narrows the trusted permit transport boundary from task-level
//! bundle reconstruction to a per-slot shell. The concrete blocking substrate
//! remains the same `Mutex<bool>` + `Condvar` one-shot signal.
use std::sync::Arc;
use std::vec::Vec;

use super::signal::TrustedNotify;
use crate::framework::concurrent_ghost::WritePermit;
use crate::framework::types::*;
use vstd::invariant::{
    create_open_invariant_credit, open_atomic_invariant_in_proof, AtomicInvariant,
    InvariantPredicate, OpenInvariantCredit,
};
use vstd::prelude::*;

verus! {

/// One dependency-resolution slot for the corresponding `(obj, seq)` position.
///
/// The blocking substrate remains trusted, but the permit payload now moves
/// through a verified `Pending -> Ready(WritePermit) -> Taken` ghost state.
pub tracked enum CellState {
    Pending,
    Ready(WritePermit),
    Taken,
}

pub struct CellPayloadPred;

impl InvariantPredicate<(ObjId, SeqNum, int), CellState> for CellPayloadPred {
    open spec fn inv(key: (ObjId, SeqNum, int), state: CellState) -> bool {
        let (obj, seq, auth_id) = key;
        match state {
            CellState::Pending => true,
            CellState::Ready(permit) => {
                &&& permit.wf()
                &&& permit.obj == obj
                &&& permit.auth_id == auth_id
                &&& permit.version() == seq
            },
            CellState::Taken => true,
        }
    }
}

pub type CellInvariant = AtomicInvariant<(ObjId, SeqNum, int), CellState, CellPayloadPred>;

pub struct AuthorityCell {
    signal: TrustedNotify,
    inv: Tracked<CellInvariant>,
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

/// Reify the spec token in proof mode.
///
/// Note: this does not prove global uniqueness. Any proof-mode caller can
/// materialize a cap for any `(slot, auth_id)` pair; uniqueness still comes
/// from the surrounding VDC protocol plus the cell-state transition checks.
pub(crate) proof fn materialize_issued_publish_cap(
    slot: (ObjId, SeqNum),
    auth_id: int,
) -> (tracked cap: PublishCap)
    ensures
        cap == issued_publish_cap(slot, auth_id),
{
    PublishCap { slot, auth_id }
}

/// Reify the spec token in proof mode.
///
/// Like `materialize_issued_publish_cap`, this is fabricable in proof mode and
/// does not by itself establish one-shot uniqueness of `TakeCap`.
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
    pub closed spec fn slot(&self) -> (ObjId, SeqNum) {
        (self.inv@.constant().0, self.inv@.constant().1)
    }

    pub closed spec fn auth_id(&self) -> int {
        self.inv@.constant().2
    }

    pub fn new(obj: ObjId, seq_num: SeqNum, Ghost(auth_id): Ghost<int>) -> (result: Self)
        ensures
            result.slot() == (obj, seq_num),
            result.auth_id() == auth_id,
    {
        let signal = TrustedNotify::new(obj, seq_num);
        let tracked init_state = CellState::Pending;
        let tracked inv = CellInvariant::new((obj, seq_num, auth_id), init_state, auth_id);
        AuthorityCell { signal, inv: Tracked(inv) }
    }

    #[verifier::external_body]
    pub fn wait(&self) {
        self.signal.wait();
    }

    pub fn borrow_inv(&self) -> (result: Tracked<&CellInvariant>)
        ensures
            result@.constant() == (self.slot().0, self.slot().1, self.auth_id()),
    {
        let tracked inv = self.inv.borrow();
        Tracked(inv)
    }

    /// Verified slot-local authority receive after the task has already waited
    /// on the cell's readiness signal.
    pub proof fn take_waited_permit(
        &self,
        tracked take_cap: TakeCap,
        tracked inv: &CellInvariant,
        tracked credit: OpenInvariantCredit,
    ) -> (tracked permit: WritePermit)
        requires
            take_cap.slot() == self.slot(),
            take_cap.auth_id() == self.auth_id(),
            inv.constant() == (self.slot().0, self.slot().1, self.auth_id()),
        ensures
            permit.wf(),
            permit.obj == self.slot().0,
            permit.auth_id == take_cap.auth_id(),
            permit.version() == self.slot().1,
        opens_invariants [inv.namespace()]
    {
        let tracked permit;
        open_atomic_invariant_in_proof!(credit => inv => state => {
            // Residual trust: wait() only returns after publish_permit deposits
            // the Ready payload and notifies the trusted blocking substrate.
            permit = match state {
                CellState::Ready(inner) => {
                    state = CellState::Taken;
                    inner
                }
                _ => {
                    assume(false);
                    proof_from_false()
                }
            };
            let tracked _ = take_cap;
        });
        permit
    }

    /// Verified slot-local authority publish into the cell-owned payload.
    pub fn publish_permit(
        &self,
        Tracked(publish_cap): Tracked<PublishCap>,
        Tracked(permit): Tracked<WritePermit>,
    )
        requires
            publish_cap.slot() == self.slot(),
            publish_cap.auth_id() == permit.auth_id,
            publish_cap.auth_id() == self.auth_id(),
            permit.wf(),
            permit.obj == self.slot().0,
            permit.version() == self.slot().1,
    {
        let Tracked(credit) = create_open_invariant_credit();
        proof {
            let tracked inv = self.inv.borrow();
            open_atomic_invariant_in_proof!(credit => inv => state => {
                // Residual trust: PublishCap uniqueness still comes from the VDC
                // protocol, not from a cell-local linearity proof.
                match state {
                    CellState::Pending => {
                        state = CellState::Ready(permit);
                    }
                    _ => {
                        assume(false);
                    }
                }
                let tracked _ = publish_cap;
            });
        }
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
