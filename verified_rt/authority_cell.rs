// Copyright (c) Mysten Labs, Inc.
// SPDX-License-Identifier: Apache-2.0
//! Pessimistic authority-transfer cell for one `(obj, seq)` slot.
//!
//! `AuthorityCell` narrows the trusted permit transport boundary from task-level
//! bundle reconstruction to per-slot handoff. The concrete blocking substrate
//! remains the same `Mutex<bool>` + `Condvar` one-shot signal.
use std::sync::Arc;
use std::vec::Vec;

use super::signal::TrustedNotify;
use crate::framework::concurrent_ghost::WritePermit;
use crate::framework::types::*;
use vstd::prelude::*;

verus! {

/// One dependency-resolution slot that also carries the logical write authority
/// for the corresponding `(obj, seq)` position.
#[verifier::external_body]
pub struct AuthorityCell {
    signal: TrustedNotify,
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
    #[verifier::external_body]
    pub proof fn take_waited_permit(&self, auth_id: int) -> (tracked permit: WritePermit)
        ensures
            permit.wf(),
            permit.obj == self.slot().0,
            permit.auth_id == auth_id,
            permit.version() == self.slot().1,
    {
        panic!("ghost-only waited authority receive")
    }

    /// Trusted slot-local authority publish.
    ///
    /// The runtime cell owns the coupling between the wakeup signal and the
    /// advanced `WritePermit`, so permit transport is localized to the slot
    /// rather than a task-level bundle helper.
    #[verifier::external_body]
    pub fn publish_permit(&self, Tracked(permit): Tracked<WritePermit>)
        requires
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
        let cell = &cells[i];
        cell.wait();
        i += 1;
    }
}

} // verus!
