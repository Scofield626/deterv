//! The liveness statement. A run maps each step `i` to the jobs done by step `i` and how many
//! joins `finish` has made, in job order, by step `i`.
#![cfg_attr(verus_keep_ghost, verus::trusted)]
use vstd::prelude::*;

verus! {

/// Jobs `0..count`; job `p` awaits job `q` only if `awaits(p, q)`.
pub ghost struct Jobs {
    pub count: nat,
    pub awaits: spec_fn(int, int) -> bool,
}

/// One step of a run.
pub ghost struct Step {
    /// The pool's view: jobs that have run to the end, in any order.
    pub done: ISet<int>,
    /// `finish`'s view: it has joined jobs `0..joins`, one at a time in task order.
    pub joins: nat,
}

/// Every job that `p` awaits is in `done`.
pub open spec fn ready(jobs: Jobs, p: int, done: ISet<int>) -> bool {
    forall|q: int| #[trigger] (jobs.awaits)(p, q) ==> done.contains(q)
}

/// Done jobs and the join count only grow; a job whose awaited jobs are all done is done at some
/// step; once the job that `finish` is joining is done, some step has made more joins.
pub open spec fn env(jobs: Jobs, run: spec_fn(nat) -> Step) -> bool {
    &&& forall|i: nat, j: nat|
        #![trigger run(i), run(j)]
        i <= j ==> run(i).done.subset_of(run(j).done) && run(i).joins <= run(j).joins
    &&& forall|p: int, i: nat|
        0 <= p < jobs.count && #[trigger] ready(jobs, p, run(i).done) ==> exists|j: nat|
            #[trigger] run(j).done.contains(p)
    &&& forall|i: nat|
        run(i).joins < jobs.count && #[trigger] run(i).done.contains(run(i).joins as int)
            ==> exists|j: nat| #[trigger] run(j).joins > run(i).joins
}

/// Every run in the environment reaches a step where `finish` has joined every job.
pub open spec fn eventually_complete(jobs: Jobs) -> bool {
    forall|run: spec_fn(nat) -> Step| #[trigger]
        env(jobs, run) ==> exists|i: nat| #[trigger] run(i).joins >= jobs.count
}

} // verus!
