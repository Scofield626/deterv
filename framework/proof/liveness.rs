//! The liveness theorem: if each job awaits only earlier jobs, `finish` joins every job.
use crate::framework::spec::liveness::{env, eventually_complete, ready, Jobs, Step};
use vstd::prelude::*;

verus! {

/// Each job awaits only earlier jobs.
pub open spec fn acyclic(jobs: Jobs) -> bool {
    forall|p: int, q: int| 0 <= p < jobs.count && #[trigger] (jobs.waits)(p, q) ==> 0 <= q < p
}

/// Some step of a run in the environment has finished jobs `0..n` and joined `n` jobs.
proof fn lemma_progress(jobs: Jobs, run: spec_fn(nat) -> Step, n: nat) -> (i: nat)
    requires
        acyclic(jobs),
        env(jobs, run),
        n <= jobs.count,
    ensures
        run(i).joined >= n,
        forall|p: int| 0 <= p < n ==> #[trigger] run(i).finished.contains(p),
    decreases n,
{
    if n == 0 {
        0
    } else {
        let i = lemma_progress(jobs, run, (n - 1) as nat);
        // Job `n - 1` awaits only jobs below it, which finished by step `i`.
        assert(ready(jobs, n - 1, run(i).finished));
        let j = choose|j: nat| #[trigger] run(j).finished.contains(n - 1);
        let k = if i <= j { j } else { i };
        if run(k).joined >= n {
            k
        } else {
            // `finish` is joining job `n - 1`, which finished by step `k`.
            choose|l: nat| #[trigger] run(l).joined > run(k).joined
        }
    }
}

/// If each job awaits only earlier jobs, `finish` joins every job in every run in the environment.
pub proof fn lemma_eventually_complete(jobs: Jobs)
    requires
        acyclic(jobs),
    ensures
        eventually_complete(jobs),
{
    assert forall|run: spec_fn(nat) -> Step| #[trigger] env(jobs, run) implies exists|i: nat|
        #[trigger] run(i).joined >= jobs.count by {
        lemma_progress(jobs, run, jobs.count);
    }
}

} // verus!
