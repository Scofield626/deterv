#[path = "../../framework/mod.rs"]
pub mod framework;
#[path = "../../verified_rt/mod.rs"]
pub mod verified_rt;

use framework::types::*;
use verified_rt::vdc::{Vdc, VdcState};
use vstd::prelude::*;

verus! {

pub fn allocation() {
    let (mut vdc, Tracked(mut state)) = Vdc::new();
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

pub fn close_once() {
    let (mut vdc, Tracked(mut state)) = Vdc::new();
    proof {
        vdc.close(&mut state);
        #[cfg(reject_double_close)]
        vdc.close(&mut state);
    }
    #[cfg(reject_closed_allocation)]
    let _ = vdc.next_task_id_with_state(Tracked(&mut state));
}

pub fn claim_terminal_object_once(
    vdc: &mut Vdc,
    obj: ObjId,
    seq: SeqNum,
    Tracked(state): Tracked<&mut VdcState>,
)
    requires
        old(vdc).cells_match(*old(state)),
        old(state).wf(),
        old(state).is_closed(),
        !old(state).claimed_terminal_objects().contains(obj),
        old(state).registered().contains_key(obj),
        old(state).registered()[obj] == seq,
        old(state).auth_ids().contains_key(obj),
{
    let ghost auth_ids = state.auth_ids();
    let _ = vdc.take_terminal_cell(obj, seq, Ghost(auth_ids), Tracked(state));
    #[cfg(reject_double_terminal_claim)]
    let _ = vdc.take_terminal_cell(obj, seq, Ghost(auth_ids), Tracked(state));
}

pub fn first_access_once(vdc: &mut Vdc, obj: ObjId, Tracked(state): Tracked<&mut VdcState>)
    requires
        old(vdc).cells_match(*old(state)),
        old(vdc).allocations_wf(*old(state)),
        old(state).wf(),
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
