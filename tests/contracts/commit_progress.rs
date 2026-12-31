#![verifier::deprecated_postcondition_mut_ref_style(true)]
//! Client checks for the temporal contracts and the boundary of their assumptions.
#[path = "../../framework/mod.rs"]
pub mod framework;
#[path = "../../verified/mod.rs"]
pub mod verified;

use framework::spec::liveness::*;
use framework::spec::runtime::DeterministicRuntime;
use framework::spec::sequential::{last_accessor, Transaction};
use framework::spec::task::Task;
use framework::store::{CommitStore, OptimisticCommitStore};
use framework::types::ObjId;
use verified::opt::commit_progress as opt;
use verified::pes::commit_progress::{Handoffs, Run};
use verified::pes::vdc::awaits;
use vstd::prelude::*;

verus! {

/// A caller can use the commit theorem before joining any workers.
proof fn before_joins<S: CommitStore, T: Task<S::Value>>(
    rt: &verified::pes::Runtime<S, T>,
    run: Run,
)
    requires
        rt.wf(),
        run.admissible(rt.handoffs()),
    ensures
        all_committed(rt.tasks().len(), run.commits),
{
    rt.lemma_commits(run);
}

proof fn before_seal<S: OptimisticCommitStore + 'static, T: Task<S::Value> + Send + 'static>(
    rt: &verified::opt::Runtime<S, T>,
    run: opt::Run,
) where S::Value: 'static, T::Output: Send + 'static
    requires
        rt.wf(),
        run.admissible(rt.tasks().len()),
    ensures
        all_committed(rt.tasks().len(), run.commits),
{
    rt.lemma_commits(run);
}

/// The last task waits for both producers, skipping a task with no objects.
/// Its task ID is smaller than either producer's ID.
proof fn multiple_predecessors() {
    let x = ObjId { id: 1 };
    let y = ObjId { id: 2 };
    let log = seq![
        Transaction { task_id: 8, access_set: ISet::empty().insert(x) },
        Transaction { task_id: 9, access_set: ISet::empty().insert(y) },
        Transaction { task_id: 3, access_set: ISet::empty() },
        Transaction { task_id: 1, access_set: ISet::empty().insert(x).insert(y) },
    ];
    reveal_with_fuel(last_accessor, 5);
    assert(log[3].access_set.contains(x));
    assert(log[3].access_set.contains(y));
    assert(last_accessor(log.take(3), x) == Some(0int));
    assert(last_accessor(log.take(3), y) == Some(1int));
    assert(awaits(log, 3, 0));
    assert(awaits(log, 3, 1));
    assert(!awaits(log, 3, 2));
    assert(forall|j: int| !#[trigger] awaits(log, 2, j));
}

/// The producer signals at step 4. The consumer starts waiting at 5,
/// wakes at 8 and commits at 10. Dropping that wake violates delivery.
proof fn delayed_notification(first: InstanceId, second: InstanceId)
    requires
        first != second,
{
    let obj = ObjId { id: 1 };
    let jobs = seq![
        Handoffs { inputs: seq![None], outputs: seq![first] },
        Handoffs { inputs: seq![Some((obj, first))], outputs: seq![second] },
    ];
    // The inner vectors give the acquisition times for k = 0 and k = 1.
    let acquired = seq![seq![2nat, 1nat], seq![9nat, 5nat]];
    let run = Run {
        commits: |i: int| Some(seq![3nat, 10nat][i]),
        signaled: |id: InstanceId|
            if id == first {
                Some(4nat)
            } else {
                Some(11nat)
            },
        woke: |id: InstanceId|
            if id == first {
                Some(8nat)
            } else {
                None
            },
        acquired: |i: int, k: nat| Some(acquired[i][k as int]),
    };
    assert(run.admissible(jobs));
    let stalled = Run { woke: |_: InstanceId| None, ..run };
    assert(!stalled.environment(jobs[1], 1)) by {
        assert(jobs[1].inputs[0] == Some((obj, first)));
    }
    assert(!stalled.admissible(jobs));
}

/// The second speculation finishes first. Its read becomes stale when
/// the first task commits. A retry is necessary for validator progress.
proof fn mixed_epoch() {
    let run = opt::Run {
        initial: |i: int| Some(seq![2nat, 1nat][i]),
        joined: |i: int| Some(seq![3nat, 6nat][i]),
        validated: |i: int| Some(seq![4nat, 7nat][i]),
        valid: |i: int| i == 0,
        retry: |i: int|
            if i == 1 {
                Some(8nat)
            } else {
                None
            },
        commits: |i: int| Some(seq![5nat, 9nat][i]),
    };
    assert(run.admissible(2));
    run.lemma_epoch_commits(2);
    let stalled = opt::Run { retry: |_: int| None, ..run };
    assert(!stalled.validator(1));
    assert(!stalled.admissible(2)) by {
        assert(stalled.environment(1));
    }
}

/// A stalled first task can coexist with a later independent commit.
/// Backward edges alone cannot establish progress.
proof fn stalled_run() {
    let commits = |i: int|
        if i == 1 {
            Some(4nat)
        } else {
            None
        };
    let waits = |i: int, j: int| i == 2 && j == 0;
    assert(reached(commits(1), 4));
    assert(unblocked(waits, commits, 0, 4));
    assert(!commit_progress(3, waits, commits)) by {
        if commit_progress(3, waits, commits) {
            let ready = |s: nat| unblocked(waits, commits, 0, s);
            assert(leads_to(ready, commits(0)));
            assert(ready(4));
        }
    }
    assert forall|t: nat| !#[trigger] prefix_committed(3, commits, t) by {
        assert(!reached(commits(0), t));
    }
    assert(!all_committed(3, commits));
}

} // verus!
