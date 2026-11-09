#[path = "../../framework/mod.rs"]
pub mod framework;
#[path = "../../verified_rt/mod.rs"]
pub mod verified_rt;

use framework::spec::liveness::{env, joins_all, ready, Jobs, Step};
use framework::spec::runtime::DeterministicRuntime;
use framework::spec::sequential::{log_task_ids, Transaction};
use framework::spec::task::Task;
use framework::store::CommitStore;
use framework::types::{ObjId, TaskId};
use verified_rt::pool::no_pool_job_panics;
use verified_rt::vdc::spawn_requires;
use verified_rt::{awaits, frontier, Runtime, TaskSpec, VTaskId};
use vstd::prelude::*;

verus! {

/// The runtime completion theorem covers arbitrary finite logs, including empty input.
pub fn completed_run<S: CommitStore, T: Task<S::Value>>(rt: &mut Runtime<S, T>) -> (out: Result<
    Vec<T::Output>,
    String,
>)
    requires
        old(rt).wf(),
    ensures
        no_pool_job_panics() ==> out is Ok,
        out is Ok ==> final(rt).state().completed() == log_task_ids(old(rt).state().log()),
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

/// Task 2 reads task 1's object, so the pessimistic job for position 1 awaits the one for 0.
pub proof fn worker_awaits_producer() {
    let obj = ObjId { id: 0 };
    let t = |id: TaskId| Transaction { task_id: id, access_set: ISet::empty().insert(obj) };
    let log = seq![t(1), t(2)];
    assert(log[1].access_set.contains(obj) && log.take(1) =~= seq![t(1)]);
    assert(awaits(log, 1, 0));
}

/// Some run in the environment starts with no job finished and none joined.
pub proof fn env_run(jobs: Jobs)
    ensures
        exists|run: spec_fn(nat) -> Step|
            env(jobs, run) && #[trigger] run(0).joined == 0 && run(0).finished
                == ISet::<int>::empty(),
{
    let run = |i: nat|
        if i == 0 {
            Step { finished: ISet::empty(), joined: 0 }
        } else {
            Step { finished: ISet::full(), joined: jobs.count }
        };
    assert forall|p: int, i: nat| 0 <= p < jobs.count && #[trigger] ready(jobs, p, run(i).finished)
        implies exists|j: nat| #[trigger] run(j).finished.contains(p) by {
        assert(run(1).finished.contains(p));
    }
    assert(env(jobs, run) && run(0).joined == 0 && run(0).finished == ISet::<int>::empty());
}

/// A job that awaits itself never finishes, so `finish` never joins it.
pub proof fn self_wait()
    ensures
        !joins_all(Jobs { count: 1, waits: |p: int, q: int| p == q }),
{
    let jobs = Jobs { count: 1, waits: |p: int, q: int| p == q };
    let run = |i: nat| Step { finished: ISet::empty(), joined: 0 };
    assert forall|p: int, i: nat| 0 <= p < jobs.count implies !#[trigger] ready(
        jobs,
        p,
        run(i).finished,
    ) by {
        assert((jobs.waits)(p, p));
    }
    assert(env(jobs, run));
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
