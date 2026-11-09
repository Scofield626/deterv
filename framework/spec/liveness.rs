//! The liveness statement. A run maps each step `i` to the jobs finished by step `i` and how many
//! jobs `finish` has joined, in order, by step `i`.
#![cfg_attr(verus_keep_ghost, verus::trusted)]
use vstd::prelude::*;

verus! {

/// Jobs `0..count`; job `p` awaits job `q` only if `waits(p, q)`.
pub ghost struct Jobs {
    pub count: nat,
    pub waits: spec_fn(int, int) -> bool,
}

/// One step of a run.
pub ghost struct Step {
    pub finished: ISet<int>,
    pub joined: nat,
}

/// Every job that `p` awaits is in `finished`.
pub open spec fn ready(jobs: Jobs, p: int, finished: ISet<int>) -> bool {
    forall|q: int| #[trigger] (jobs.waits)(p, q) ==> finished.contains(q)
}

/// Finished jobs and the joined count only grow; a job whose awaited jobs have all finished is
/// finished at some step; once the job that `finish` is joining has finished, some step has
/// joined more.
pub open spec fn env(jobs: Jobs, run: spec_fn(nat) -> Step) -> bool {
    &&& forall|i: nat, j: nat|
        #![trigger run(i), run(j)]
        i <= j ==> run(i).finished.subset_of(run(j).finished) && run(i).joined <= run(j).joined
    &&& forall|p: int, i: nat|
        0 <= p < jobs.count && #[trigger] ready(jobs, p, run(i).finished) ==> exists|j: nat|
            #[trigger] run(j).finished.contains(p)
    &&& forall|i: nat|
        run(i).joined < jobs.count && #[trigger] run(i).finished.contains(run(i).joined as int)
            ==> exists|j: nat| #[trigger] run(j).joined > run(i).joined
}

/// Every run in the environment reaches a step where `finish` has joined every job.
pub open spec fn eventually_complete(jobs: Jobs) -> bool {
    forall|run: spec_fn(nat) -> Step| #[trigger]
        env(jobs, run) ==> exists|i: nat| #[trigger] run(i).joined >= jobs.count
}

} // verus!
