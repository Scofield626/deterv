//! Liveness at two milestones. A join run tracks finished and joined jobs.
//! A commit run records the first application of each task's effects.
#![cfg_attr(verus_keep_ghost, verus::trusted)]
use vstd::prelude::*;

verus! {

/// Jobs `0..count`; job `p` awaits job `q` only if `awaits(p, q)`.
pub ghost struct Jobs {
    pub count: nat,
    pub awaits: spec_fn(int, int) -> bool,
}

/// How far a run has got at one step.
pub ghost struct Progress {
    /// Jobs the pool has run to the end. They end in any order, so this is a set.
    pub done: ISet<int>,
    /// How many jobs `finish` has joined. It joins in job order, so these are jobs `0..prefix`.
    pub prefix: nat,
}

/// Every job that `p` awaits is in `done`.
pub open spec fn ready(jobs: Jobs, p: int, done: ISet<int>) -> bool {
    forall|q: int| #[trigger] (jobs.awaits)(p, q) ==> done.contains(q)
}

/// Done jobs stay done, and the prefix only grows.
pub open spec fn monotone(run: spec_fn(nat) -> Progress) -> bool {
    forall|i: nat, j: nat|
        #![trigger run(i), run(j)]
        i <= j ==> run(i).done.subset_of(run(j).done) && run(i).prefix <= run(j).prefix
}

/// A job whose awaited jobs are all done is done at some step.
pub open spec fn pool_fair(jobs: Jobs, run: spec_fn(nat) -> Progress) -> bool {
    forall|p: int, i: nat|
        0 <= p < jobs.count && #[trigger] ready(jobs, p, run(i).done) ==> exists|j: nat| #[trigger]
            run(j).done.contains(p)
}

/// Once the next job that `finish` joins is done, its join returns at some step.
pub open spec fn join_returns(jobs: Jobs, run: spec_fn(nat) -> Progress) -> bool {
    forall|i: nat|
        run(i).prefix < jobs.count && #[trigger] run(i).done.contains(run(i).prefix as int)
            ==> exists|j: nat| #[trigger] run(j).prefix > run(i).prefix
}

/// The environment: what the theorem assumes of the pool and of each join.
pub open spec fn env(jobs: Jobs, run: spec_fn(nat) -> Progress) -> bool {
    monotone(run) && pool_fair(jobs, run) && join_returns(jobs, run)
}

/// Every run in the environment reaches a step where `finish` has joined every job.
pub open spec fn eventually_complete(jobs: Jobs) -> bool {
    forall|run: spec_fn(nat) -> Progress| #[trigger]
        env(jobs, run) ==> exists|i: nat| #[trigger] run(i).prefix >= jobs.count
}

/// A milestone records its first occurrence. None allows a permanent stall.
/// Commits are indexed by log position, independent of task IDs or commit order.
pub type Event = Option<nat>;

pub type Commits = spec_fn(int) -> Event;

pub type Waits = spec_fn(int, int) -> bool;

/// A reached milestone stays reached, including after a signal is consumed.
pub open spec fn reached(event: Event, t: nat) -> bool {
    event matches Some(when) && when <= t
}

/// On every suffix where p holds now, q holds now or at some later time.
pub open spec fn leads_to(p: spec_fn(nat) -> bool, q: Event) -> bool {
    forall|t: nat| #[trigger] p(t) ==> exists|u: nat| t <= u && #[trigger] reached(q, u)
}

pub open spec fn unblocked(waits: Waits, commits: Commits, i: int, t: nat) -> bool {
    forall|j: int| #[trigger] waits(i, j) ==> reached(commits(j), t)
}

pub open spec fn prefix_committed(n: nat, commits: Commits, t: nat) -> bool {
    forall|i: int| 0 <= i < n ==> #[trigger] reached(commits(i), t)
}

pub open spec fn all_committed(n: nat, commits: Commits) -> bool {
    exists|t: nat| #[trigger] prefix_committed(n, commits, t)
}

pub open spec fn commit_progress(n: nat, waits: Waits, commits: Commits) -> bool {
    forall|i: int|
        0 <= i < n ==> leads_to(|s: nat| unblocked(waits, commits, i, s), #[trigger] commits(i))
}

} // verus!
