//! Progress of the joined prefix and the committed prefix under their respective assumptions.
use crate::framework::spec::liveness::*;
use vstd::prelude::*;

verus! {

/// Each job awaits only earlier jobs.
pub open spec fn acyclic(jobs: Jobs) -> bool {
    forall|p: int, q: int| 0 <= p < jobs.count && #[trigger] (jobs.awaits)(p, q) ==> 0 <= q < p
}

/// Some step of a run in the environment has done and joined jobs `0..n`.
proof fn lemma_progress(jobs: Jobs, run: spec_fn(nat) -> Progress, n: nat) -> (i: nat)
    requires
        acyclic(jobs),
        env(jobs, run),
        n <= jobs.count,
    ensures
        run(i).prefix >= n,
        forall|p: int| 0 <= p < n ==> #[trigger] run(i).done.contains(p),
    decreases n,
{
    if n == 0 {
        0
    } else {
        let i = lemma_progress(jobs, run, (n - 1) as nat);
        // Job `n - 1` awaits only jobs below it, which are done by step `i`.
        assert(ready(jobs, n - 1, run(i).done));
        let j = choose|j: nat| #[trigger] run(j).done.contains(n - 1);
        let k = if i <= j {
            j
        } else {
            i
        };
        if run(k).prefix >= n {
            k
        } else {
            // `finish` is joining job `n - 1`, which is done by step `k`.
            choose|l: nat| #[trigger] run(l).prefix > run(k).prefix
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
    assert forall|run: spec_fn(nat) -> Progress| #[trigger] env(jobs, run) implies exists|i: nat|
     #[trigger]
        run(i).prefix >= jobs.count by {
        lemma_progress(jobs, run, jobs.count);
    }
}

proof fn advance(p: spec_fn(nat) -> bool, q: Event, t: nat) -> (u: nat)
    requires
        leads_to(p, q),
        p(t),
    ensures
        t <= u,
        reached(q, u),
{
    choose|u: nat| t <= u && #[trigger] reached(q, u)
}

/// For persistent milestones the witness is the later of the enabling step
/// and the commit. Runtime proofs therefore need only establish occurrence.
proof fn lemma_commit_progress(n: nat, waits: Waits, commits: Commits)
    requires
        forall|i: int, s: nat|
            0 <= i < n && #[trigger] unblocked(waits, commits, i, s) ==> commits(i) is Some,
    ensures
        commit_progress(n, waits, commits),
{
    assert forall|i: int| 0 <= i < n implies leads_to(
        |s: nat| unblocked(waits, commits, i, s),
        #[trigger] commits(i),
    ) by {
        assert forall|s: nat| #[trigger] unblocked(waits, commits, i, s) implies exists|t: nat|
            s <= t && #[trigger] reached(commits(i), t) by {
            let when = commits(i)->Some_0;
            let t = if when <= s {
                s
            } else {
                when
            };
            assert(reached(commits(i), t));
        }
    }
}

/// Induct on the committed prefix. Independent later commits need not wait
/// for the frontier and are preserved when it passes them.
proof fn commit_prefix(jobs: Jobs, commits: Commits, n: nat) -> (t: nat)
    requires
        n <= jobs.count,
        acyclic(jobs),
        commit_progress(jobs.count, jobs.awaits, commits),
    ensures
        prefix_committed(n, commits, t),
    decreases n,
{
    if n == 0 {
        assert(prefix_committed(n, commits, 0));
        0
    } else {
        let i = n - 1;
        let s = commit_prefix(jobs, commits, i as nat);
        let waits = jobs.awaits;
        assert(unblocked(waits, commits, i, s));
        let t = advance(|t: nat| unblocked(waits, commits, i, t), commits(i), s);
        assert forall|j: int| 0 <= j < n implies #[trigger] reached(commits(j), t) by {
            if j < i {
                assert(reached(commits(j), s));
            }
        }
        assert(prefix_committed(n, commits, t));
        t
    }
}

/// The same backward-edge criterion as for joins, applied at commit points.
/// No job completion, join or successful return is required.
pub proof fn theorem_liveness(jobs: Jobs, commits: Commits)
    requires
        acyclic(jobs),
        forall|i: int, s: nat|
            0 <= i < jobs.count && #[trigger] unblocked(jobs.awaits, commits, i, s) ==> commits(
                i,
            ) is Some,
    ensures
        all_committed(jobs.count, commits),
{
    lemma_commit_progress(jobs.count, jobs.awaits, commits);
    commit_prefix(jobs, commits, jobs.count);
}

} // verus!
