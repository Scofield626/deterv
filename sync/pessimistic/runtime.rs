// Copyright (c) Mysten Labs, Inc.
// SPDX-License-Identifier: Apache-2.0
//! Trusted runtime adapters for pessimistic scheduling.
//!
//! These wrap the actual runtime primitives (Tokio Notify, etc.) with
//! `#[verifier::external_body]` postconditions that the framework relies on.
use super::protocol::CommitProof;
use crate::framework::ghost_state::*;
use crate::framework::types::*;
use vstd::map::Map;
use vstd::prelude::*;
use vstd::set::Set;

verus! {

/// Trusted adapter for the runtime notification mechanism.
pub struct TrustedNotifyAdapter {
    _private: u8,
}

impl TrustedNotifyAdapter {
    /// Create a stub adapter for proof-only use.
    #[verifier::external_body]
    pub fn stub_for_proof() -> (result: Self) {
        TrustedNotifyAdapter { _private: 0 }
    }

    /// Trusted: after this returns, all deps in the permit are resolved.
    ///
    /// In a real system, this blocks on Tokio Notify until predecessors signal.
    #[verifier::external_body]
    pub proof fn await_deps_proof(permit: &TaskPermit, dep_state: &DepState)
        ensures
            all_deps_resolved(*dep_state, *permit),
    {
    }

    /// Trusted: signal successors that written objects have advanced.
    ///
    /// Requires a linear `CommitProof` whose writes match the write set,
    /// enforcing commit-before-signal ordering structurally.
    #[verifier::external_body]
    pub fn notify_successors(&self, write_set: &Ghost<Set<ObjId>>, tracked proof: CommitProof)
        requires
            proof.writes == write_set@,
    {
        unimplemented!()
    }
}

} // verus!
