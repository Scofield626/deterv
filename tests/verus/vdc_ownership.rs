#[path = "../../framework/mod.rs"]
pub mod framework;
#[path = "../../verified_rt/mod.rs"]
pub mod verified_rt;

use framework::types::*;
use verified_rt::vdc::{Vdc, VdcState};
use vstd::prelude::*;

verus! {

pub fn allocation() {
    let (vdc, Tracked(mut state)) = Vdc::new();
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
    let (first, Tracked(first_state)) = Vdc::new();
    let (second, Tracked(mut second_state)) = Vdc::new();
    let _ = first.next_task_id_with_state(Tracked(&mut second_state));
}

pub fn close_once() {
    let (vdc, Tracked(mut state)) = Vdc::new();
    proof {
        vdc.close(&mut state);
        #[cfg(reject_double_close)]
        vdc.close(&mut state);
    }
    #[cfg(reject_closed_allocation)]
    let _ = vdc.next_task_id_with_state(Tracked(&mut state));
}

pub fn harvest_once(vdc: &Vdc, obj: ObjId, seq: SeqNum, Tracked(state): Tracked<&mut VdcState>)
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
        cells.push(verified_rt::authority_cell::PriorCell::Predecessor(cell));
        let tracked permits = Seq::<framework::permissions::AccessPermit>::tracked_empty();
        vdc.remove_prior(&slots, &cells, Tracked(&permits));
    }
    #[cfg(reject_double_harvest)]
    let _ = vdc.take_terminal_cell(obj, seq, Ghost(auth_ids), Tracked(state));
}

pub fn first_access_once(vdc: &Vdc, obj: ObjId, Tracked(state): Tracked<&mut VdcState>)
    requires
        vdc.state_matches(*old(state)),
        !old(state).is_closed(),
        !old(state).registered().contains_key(obj),
        old(state).auth_ids().contains_key(obj),
{
    let mut slots = Vec::new();
    slots.push((obj, SeqNum { value: INITIAL_VERSION }));
    if let Some(spec) = verified_rt::TaskSpec::try_new(slots) {
        if let Some(task) = vdc.next_task_id_with_state(Tracked(state)) {
            let ghost ids = state.auth_ids();
            let bundle = vdc.register_task_bundle_with_state(
                task,
                &spec,
                Ghost(ids),
                Tracked(state),
            );
            assert(bundle.prior_cells@[0] is Initial);
            assert(bundle.prior_cells@[0].slot().0 == obj);
            assert(bundle.prior_cells@[0].accepts_input(
                bundle.prior_take_caps@[0],
                bundle.initial_permits@,
            ));
            assert(bundle.initial_permits@.contains_key(obj));
            assert(bundle.initial_permits@[obj].version().value == INITIAL_VERSION);
            #[cfg(reject_repeated_first_access)]
            if let Some(next) = vdc.next_task_id_with_state(Tracked(state)) {
                let _ = vdc.register_task_bundle_with_state(
                    next,
                    &spec,
                    Ghost(ids),
                    Tracked(state),
                );
            }
        }
    }
}

} // verus!
