// Copyright (c) Mysten Labs, Inc.
// SPDX-License-Identifier: Apache-2.0
//! Executable-side wrapper skeleton for the VerusSync protocol.
//!
//! Phase A keeps a conservative executable surface while we establish the
//! state-machine track and refinement bridge.
use crate::sync::runtime_adapters::{TrustedMapAdapter, TrustedNotifyAdapter};
use crate::sync::vdc_sm;
use crate::types::*;
use vstd::prelude::*;

verus! {

pub struct VerifiedVdcExec {
    pub map_rt: TrustedMapAdapter,
    pub notify_rt: TrustedNotifyAdapter,
    pub tracked inst: vdc_sm::VdcSM::Instance,
}

impl VerifiedVdcExec {
    /// Phase A executable shape: preserves ignore-flag behavior while we build
    /// transition-backed `atomic_with_ghost!` linearization points.
    pub fn get_prior_dependency_and_update_exec(
        &self,
        _task_id: TaskId,
        obj_versions: Vec<(ObjId, SeqNum)>,
        ignore_prior: bool,
        ignore_next: bool,
    ) -> (res: (Vec<ObjKey>, Vec<ObjKey>))
        requires
            obj_versions@.len() > 0,
        ensures
            ignore_prior ==> res.0@.len() == 0,
            ignore_next ==> res.1@.len() == 0,
    {
        let prior = Vec::new();
        let next = Vec::new();

        if ignore_prior {
            assert(prior@.len() == 0);
        }
        if ignore_next {
            assert(next@.len() == 0);
        }
        (prior, next)
    }
}

} // verus!
