#[path = "../../framework/mod.rs"]
pub mod framework;
#[path = "../../verified_rt/mod.rs"]
pub mod verified_rt;

use framework::spec::sequential::{log_task_ids, sequential_execution, Transaction};
use framework::types::{ObjId, SeqNum, TaskId};
use verified_rt::pool::no_pool_job_panics;
use verified_rt::vdc::VdcState;
use verified_rt::{finish_run, frontier, TaskHandle, TerminalPermits, Vdc};
use vstd::prelude::*;

verus! {

/// The runtime completion theorem covers arbitrary finite logs, including empty input.
pub fn completed_run<T>(
    vdc: &mut Vdc,
    handles: Vec<TaskHandle<T>>,
    terminals: Vec<(ObjId, SeqNum)>,
    Tracked(state): Tracked<&mut VdcState>,
) -> (output: (Vec<T>, Tracked<TerminalPermits>))
    requires
        old(vdc).cells_match(*old(state)),
        old(state).wf(),
        !old(state).is_closed(),
        no_pool_job_panics(),
        // Handles cover the whole registration log in its order.
        handles.len() == old(state).log().len(),
        forall|i: int|
            0 <= i < handles.len() ==> (#[trigger] handles@[i]).wf() && handles@[i].task_id()
                == old(state).log()[i].task_id && old(state).registered_outputs(
                handles@[i].task_id(),
                handles@[i].outputs(),
            ),
        // Terminal slots cover each registered object once, at its final version.
        forall|i: int|
            0 <= i < terminals.len() ==> old(state).registered().contains_key(
                (#[trigger] terminals@[i]).0,
            ) && old(state).registered()[terminals@[i].0] == terminals@[i].1,
        forall|i: int, j: int|
            0 <= i < j < terminals.len() ==> (#[trigger] terminals@[i]).0 != (
            #[trigger] terminals@[j]).0,
        forall|obj: ObjId| #[trigger]
            old(state).registered().contains_key(obj) ==> exists|i: int|
                0 <= i < terminals.len() && (#[trigger] terminals@[i]).0 == obj,
    ensures
        final(state).completed() == log_task_ids(old(state).log()),
        final(state).final_state(output.1@) == sequential_execution(old(state).log()),
        output.0.len() == handles.len(),
{
    finish_run(vdc, handles, terminals, Tracked(state))
}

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

/// Task IDs are positions plus one: with T5 done before T4, the frontier stays at T4 (position 3), then skips to T6.
pub proof fn frontier_skips_done_tasks() {
    let log = Seq::new(
        6,
        |i: int| Transaction { task_id: (i + 1) as TaskId, access_set: ISet::empty() },
    );
    let done = ISet::empty().insert(1).insert(2).insert(3).insert(5);
    reveal_with_fuel(frontier, 6);
    assert(frontier(log, done) == 3);
    assert(frontier(log, done.insert(4)) == 5);
}

} // verus!
