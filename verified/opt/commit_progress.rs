//! Progress for one sealed epoch. Workers may finish out of order.
//! The validator joins, validates and commits one task before joining the next.
use super::runtime::Runtime;
use crate::framework::proof::liveness::theorem_liveness;
use crate::framework::spec::liveness::*;
use crate::framework::spec::runtime::DeterministicRuntime;
use crate::framework::spec::task::Task;
use crate::framework::store::OptimisticCommitStore;
use vstd::prelude::*;

verus! {

/// Shared by the executable speculation contract and the progress proof.
pub open spec fn can_execute(used: nat) -> bool {
    used < 2
}

pub open spec fn attempts(valid: bool) -> nat {
    if valid {
        1
    } else {
        2
    }
}

/// Unlike independent speculation jobs, each commit waits for the previous one.
pub open spec fn commit_order(n: nat) -> Jobs {
    Jobs { count: n, awaits: |i: int, j: int| i > 0 && j == i - 1 }
}

pub ghost struct Run {
    pub initial: spec_fn(int) -> Event,
    pub retry: spec_fn(int) -> Event,
    pub joined: spec_fn(int) -> Event,
    pub validated: spec_fn(int) -> Event,
    pub valid: spec_fn(int) -> bool,
    pub commits: Commits,
}

impl Run {
    /// Each speculation finishes. Once the validator reaches that handle
    /// the pool delivers the worker's output.
    pub open spec fn environment(self, i: int) -> bool {
        let turn = i == 0 || (self.commits)(i - 1) is Some;
        &&& (self.initial)(i) is Some
        &&& turn && (self.initial)(i) is Some ==> (self.joined)(i) is Some
    }

    /// Each enabled validator segment completes. A stale execution needs
    /// budget for a retry. No other commit can race with that retry.
    pub open spec fn validator(self, i: int) -> bool {
        let valid = (self.valid)(i);
        let checked = (self.validated)(i) is Some;
        let accepted = if valid {
            (self.initial)(i)
        } else {
            (self.retry)(i)
        };
        &&& (self.joined)(i) is Some ==> checked
        &&& checked && !valid && can_execute(1) ==> (self.retry)(i) is Some
        &&& checked && accepted is Some ==> (self.commits)(i) is Some
    }

    pub open spec fn admissible(self, n: nat) -> bool {
        forall|i: int| 0 <= i < n ==> #[trigger] self.environment(i) && self.validator(i)
    }

    pub proof fn lemma_epoch_commits(self, n: nat)
        requires
            self.admissible(n),
        ensures
            all_committed(n, self.commits),
    {
        let jobs = commit_order(n);
        let commits = self.commits;
        assert forall|i: int, s: nat|
            0 <= i < n && #[trigger] unblocked(jobs.awaits, commits, i, s) implies commits(
            i,
        ) is Some by {
            if i > 0 {
                assert((jobs.awaits)(i, i - 1));
            }
            assert(self.environment(i));
            assert((self.validated)(i) is Some);
            assert(can_execute(1));
            if !(self.valid)(i) {
                assert((self.retry)(i) is Some);
            }
        }
        theorem_liveness(jobs, commits);
    }
}

impl<'a, S, T> Runtime<'a, S, T> where
    S: OptimisticCommitStore + 'static,
    S::Value: 'static,
    T: Task<S::Value> + Send + 'static,
    T::Output: Send + 'static,
 {
    /// Applies before finish seals the in-flight epoch, including a partial one.
    pub proof fn lemma_commits(&self, run: Run)
        requires
            self.wf(),
            run.admissible(self.tasks().len()),
        ensures
            all_committed(self.tasks().len(), run.commits),
    {
        run.lemma_epoch_commits(self.tasks().len());
    }
}

} // verus!
