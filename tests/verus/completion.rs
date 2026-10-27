#[path = "../../framework/mod.rs"]
pub mod framework;
#[path = "../../verified_rt/mod.rs"]
pub mod verified_rt;

use framework::spec::sequential::log_task_ids;
use framework::types::ObjId;
use verified_rt::vdc::VdcState;
use verified_rt::{TaskHandle, TerminalPermits};
use vstd::prelude::*;

verus! {

// After its producer completes, the registration lemma supplies the task's input receipts.
pub fn join_after_producer(handle: TaskHandle<()>, Tracked(state): Tracked<&mut VdcState>)
    requires
        handle.wf(),
        old(state).wf(),
        old(state).log().len() == 2,
        old(state).log()[1].task_id == handle.task_id(),
        old(state).registered_outputs(handle.task_id(), handle.outputs()),
        old(state).completed().contains(old(state).log()[0].task_id),
{
    proof {
        state.lemma_prefix_published(1);
    }
    let _ = handle.join_with_state(Tracked(state));
}

// Without the producer's completion, the task's input receipt is missing.
#[cfg(reject_join_before_producer)]
pub fn join_before_producer(
    handle: TaskHandle<()>,
    Tracked(state): Tracked<&mut VdcState>,
    obj: ObjId,
)
    requires
        handle.wf(),
        old(state).wf(),
        old(state).log().len() == 2,
        old(state).log()[0].access_set.contains(obj),
        old(state).log()[1].access_set.contains(obj),
        old(state).log()[1].task_id == handle.task_id(),
        old(state).registered_outputs(handle.task_id(), handle.outputs()),
        !old(state).completed().contains(old(state).log()[0].task_id),
{
    let _ = handle.join_with_state(Tracked(state));
}

// Recording a completion directly also needs the task's input receipts.
#[cfg(reject_record_before_producer)]
pub proof fn record_before_producer(
    tracked state: &mut VdcState,
    tracked done: verified_rt::TaskCompletion,
    obj: ObjId,
)
    requires
        old(state).wf(),
        old(state).log().len() == 2,
        old(state).log()[0].access_set.contains(obj),
        old(state).log()[1].access_set.contains(obj),
        old(state).log()[1].task_id == done.task_id(),
        old(state).registered_outputs(done.task_id(), done.outputs()),
        !old(state).completed().contains(old(state).log()[0].task_id),
{
    state.record_completion(done);
}

// Collecting every object's final permit does not certify empty-footprint task completion.
#[cfg(reject_missing_completion)]
pub proof fn finish_without_joins(
    tracked state: &VdcState,
    tracked terminal_permits: &TerminalPermits,
)
    requires
        state.wf(),
        state.is_closed(),
        state.claimed_terminal_objects() == state.registered().dom(),
        state.terminal_matches(*terminal_permits),
{
    state.finish(terminal_permits);
}

// Object and version agreement cannot substitute for the controller's authority identity.
#[cfg(reject_foreign_terminal)]
pub proof fn finish_with_foreign_permit(
    tracked state: &VdcState,
    tracked terminal_permits: &TerminalPermits,
    obj: ObjId,
)
    requires
        state.wf(),
        state.is_closed(),
        state.completed() == log_task_ids(state.log()),
        state.claimed_terminal_objects() == state.registered().dom(),
        terminal_permits.wf(),
        terminal_permits.permits.dom() == state.claimed_terminal_objects(),
        forall|o: ObjId| #[trigger]
            terminal_permits.permits.contains_key(o) ==> state.registered().contains_key(o)
                && state.auth_ids().contains_key(o) && terminal_permits.permits[o].version()
                == state.registered()[o],
        terminal_permits.permits.contains_key(obj),
        terminal_permits.permits[obj].auth_id != state.auth_ids()[obj],
{
    state.finish(terminal_permits);
}

// A permit from the correct authority must still carry the final registered version.
#[cfg(reject_wrong_terminal_version)]
pub proof fn finish_with_wrong_version(
    tracked state: &VdcState,
    tracked terminal_permits: &TerminalPermits,
    obj: ObjId,
)
    requires
        state.wf(),
        state.is_closed(),
        state.completed() == log_task_ids(state.log()),
        state.claimed_terminal_objects() == state.registered().dom(),
        terminal_permits.wf(),
        terminal_permits.permits.dom() == state.claimed_terminal_objects(),
        forall|o: ObjId| #[trigger]
            terminal_permits.permits.contains_key(o) ==> state.registered().contains_key(o)
                && state.auth_ids().contains_key(o) && terminal_permits.permits[o].auth_id
                == state.auth_ids()[o],
        terminal_permits.permits.contains_key(obj),
        terminal_permits.permits[obj].version() != state.registered()[obj],
{
    state.finish(terminal_permits);
}

} // verus!
