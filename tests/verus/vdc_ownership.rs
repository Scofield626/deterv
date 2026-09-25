// Copyright (c) Mysten Labs, Inc.
// SPDX-License-Identifier: Apache-2.0
#[path = "../../framework/mod.rs"]
pub mod framework;
#[path = "../../verified_rt/mod.rs"]
pub mod verified_rt;

use framework::types::*;
use verified_rt::vdc::{TrustedVdc, TrustedVdcState};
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

// Rejection requires no controller-ID inequality theorem: equality is unproven.
#[cfg(reject_unproven_controller_match)]
pub fn unproven_controller_match() {
    let (first, Tracked(first_state)) = TrustedVdc::new();
    let (second, Tracked(mut second_state)) = TrustedVdc::new();
    let _ = first.next_task_id_with_state(Tracked(&mut second_state));
}

pub fn close_once() {
    let (vdc, Tracked(mut state)) = TrustedVdc::new();
    proof {
        vdc.close(&mut state);
        #[cfg(reject_double_close)]
        vdc.close(&mut state);
    }
    #[cfg(reject_closed_allocation)]
    let _ = vdc.next_task_id_with_state(Tracked(&mut state));
}

pub fn harvest_once(
    vdc: &TrustedVdc,
    obj: ObjId,
    seq: SeqNum,
    Tracked(state): Tracked<&mut TrustedVdcState>,
)
    requires
        vdc.state_matches(*old(state)),
        old(state).is_closed(),
        !old(state).harvested().contains(obj),
        old(state).registered().contains_key(obj),
        old(state).registered()[obj] == seq,
        old(state).auth_ids().contains_key(obj),
{
    let ghost auth_ids = state.auth_ids();
    let (cell, _) = vdc.take_terminal_cell(obj, seq, Ghost(auth_ids), Tracked(state));
    #[cfg(reject_unowned_cleanup)]
    {
        let mut slots = Vec::new();
        slots.push((obj, seq));
        let mut cells = Vec::new();
        cells.push(cell);
        let tracked permits = Seq::<framework::concurrent_ghost::AccessPermit>::tracked_empty();
        vdc.remove_prior(&slots, &cells, Tracked(&permits));
    }
    #[cfg(reject_double_harvest)]
    let _ = vdc.take_terminal_cell(obj, seq, Ghost(auth_ids), Tracked(state));
}

} // verus!
