#[path = "../../framework/mod.rs"]
pub mod framework;
#[path = "../../verified_rt/mod.rs"]
pub mod verified_rt;

use framework::spec::runtime::DeterministicRuntime;
use framework::spec::sequential::{log_task_ids, Transaction};
use framework::spec::task::Task;
use framework::store::CommitStore;
use framework::types::{ObjId, TaskId};
use verified_rt::task::spawn_requires;
use verified_rt::vdc::VdcState;
use verified_rt::{frontier, Runtime, TaskSpec, TerminalPermits, VTaskId};
use vstd::prelude::*;

verus! {

/// The runtime completion theorem covers arbitrary finite logs, including empty input.
pub fn completed_run<S: CommitStore, T: Task<S::Value>>(rt: &mut Runtime<S, T>) -> (results: Vec<
    T::Output,
>)
    requires
        old(rt).wf(),
    ensures
        final(rt).state().completed() == log_task_ids(old(rt).state().log()),
{
    rt.finish()
}

// A detached task has no handle, so `finish` cannot join it.
#[cfg(reject_detached_finish)]
pub fn finish_after_detached<S: CommitStore + 'static, T: Task<S::Value> + Send + 'static>(
    rt: &mut Runtime<S, T>,
    spec: TaskSpec,
    id: VTaskId,
    task: T,
) where T::Output: Send + 'static
    requires
        old(rt).wf(),
        spawn_requires(old(rt).state(), id.id(), spec.view()),
{
    let _ = rt.spawn_detached(spec, id, task);
    let _ = rt.finish();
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
