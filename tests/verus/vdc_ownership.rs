// Copyright (c) Mysten Labs, Inc.
// SPDX-License-Identifier: Apache-2.0
#[path = "../../framework/mod.rs"]
pub mod framework;
#[path = "../../verified_rt/mod.rs"]
pub mod verified_rt;

use verified_rt::vdc::TrustedVdc;
use vstd::prelude::*;

verus! {

pub fn allocation() {
    let (vdc, Tracked(mut state)) = TrustedVdc::new();
    let ghost before = state.allocated_task_ids();
    if let Some(task) = vdc.next_task_id_with_state(Tracked(&mut state)) {
        proof {
            assert(!before.contains(task.id()));
            assert(state.allocated_task_ids().contains(task.id()));
            #[cfg(reject_contradiction)]
            assert(false);
        }
    }
}

#[cfg(reject_foreign_state)]
pub fn foreign_state() {
    let (first, Tracked(first_state)) = TrustedVdc::new();
    let (second, Tracked(mut second_state)) = TrustedVdc::new();
    let _ = first.next_task_id_with_state(Tracked(&mut second_state));
}

} // verus!
