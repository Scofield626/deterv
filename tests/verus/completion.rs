// Copyright (c) Mysten Labs, Inc.
// SPDX-License-Identifier: Apache-2.0
#[path = "../../framework/mod.rs"]
pub mod framework;
#[path = "../../verified_rt/mod.rs"]
pub mod verified_rt;

use verified_rt::vdc::TrustedVdcState;
use verified_rt::ConcurrentRtState;
use vstd::prelude::*;

verus! {

// Harvesting every object does not certify empty-footprint task completion.
#[cfg(reject_missing_completion)]
pub proof fn finish_without_joins(
    tracked state: &TrustedVdcState,
    tracked concurrent: &ConcurrentRtState,
)
    requires
        state.history_wf(),
        state.is_closed(),
        state.harvested() == state.registered().dom(),
        state.terminal_matches(*concurrent),
{
    state.finish(concurrent);
}

} // verus!
