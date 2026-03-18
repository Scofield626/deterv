// Copyright (c) Mysten Labs, Inc.
// SPDX-License-Identifier: Apache-2.0
//! Trusted runtime adapters for concurrent commit finalization.
use crate::framework::concurrent_ghost::WriteFragList;
use crate::framework::types::*;
use std::vec::Vec;
use vstd::prelude::*;

verus! {

/// Trusted concurrent runtime boundary for wait/signal and commit finalization.
pub struct TrustedConcurrentNotifyAdapter {
    _private: u8,
}

impl TrustedConcurrentNotifyAdapter {
    /// Create a stub adapter for proof-only use.
    #[verifier::external_body]
    pub fn stub_for_proof() -> (result: Self) {
        TrustedConcurrentNotifyAdapter { _private: 0 }
    }

    /// Trusted: wait until this task's dependencies are resolved.
    #[verifier::external_body]
    pub fn wait_for_deps(&self, _write_set: &Vec<(ObjId, SeqNum)>) {
    }

    /// Trusted: wake all successor tasks waiting on this write set.
    #[verifier::external_body]
    pub fn signal_successors(&self, _write_set: &Vec<(ObjId, SeqNum)>) {
    }

    /// Trusted boundary that finalizes the already-committed fragment bundle.
    #[verifier::external_body]
    pub fn finalize_committed_frags(
        &self,
        _write_set: &Vec<(ObjId, SeqNum)>,
        frags: WriteFragList,
    ) -> (result: WriteFragList)
        requires
            frags.wf(),
        ensures
            result.wf(),
            result.len == frags.len,
            result.view() == frags.view(),
            result.objs() == frags.objs(),
            result.versions() == frags.versions(),
    {
        frags
    }
}

} // verus!
