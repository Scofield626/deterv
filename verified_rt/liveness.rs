//! Join tasks in log order under a frontier invariant.
//! `finish` implements the top-level `DeterministicRuntime` statement for the registration log.
use super::pool::{no_pool_job_panics, Joins};
use super::refinement::lemma_serial_values;
use super::runtime::Runtime;
use super::spec::state_after;
use super::vdc::input_versions;
use crate::framework::proof::liveness::{acyclic, lemma_joins_all};
use crate::framework::proof::sequential::lemma_last_accessor;
use crate::framework::spec::liveness::Jobs;
use crate::framework::spec::runtime::DeterministicRuntime;
use crate::framework::spec::sequential::{last_accessor, log_task_ids, Transaction};
use crate::framework::spec::task::Task;
use crate::framework::store::CommitStore;
use crate::framework::types::*;
use vstd::prelude::*;

verus! {

/// The earliest log position whose task is not in `done`, or `log.len()` when all are done.
pub open spec fn frontier(log: Seq<Transaction>, done: ISet<TaskId>) -> int
    decreases log.len(),
{
    if log.len() > 0 && done.contains(log[0].task_id) {
        1 + frontier(log.drop_first(), done)
    } else {
        0
    }
}

/// Every task before the frontier is done, and the task at the frontier is not.
pub proof fn lemma_frontier(log: Seq<Transaction>, done: ISet<TaskId>)
    ensures
        0 <= frontier(log, done) <= log.len(),
        forall|q: int| 0 <= q < frontier(log, done) ==> done.contains(#[trigger] log[q].task_id),
        frontier(log, done) < log.len() ==> !done.contains(log[frontier(log, done)].task_id),
    decreases log.len(),
{
    if log.len() > 0 && done.contains(log[0].task_id) {
        lemma_frontier(log.drop_first(), done);
        assert(forall|q: int| 0 < q < log.len() ==> #[trigger] log[q] == log.drop_first()[q - 1]);
    }
}

/// A growing done set never moves the frontier back; completing the frontier task moves it forward.
pub proof fn lemma_frontier_monotone(log: Seq<Transaction>, done: ISet<TaskId>, later: ISet<TaskId>)
    requires
        done.subset_of(later),
    ensures
        frontier(log, done) <= frontier(log, later),
        frontier(log, done) < log.len() && later.contains(log[frontier(log, done)].task_id)
            ==> frontier(log, later) > frontier(log, done),
{
    lemma_frontier(log, done);
    lemma_frontier(log, later);
}

/// The worker for log position `p` awaits the worker for `q` when `q` is the last task before `p`
/// to access an object that `p` accesses: that worker publishes the cell `p` takes.
pub open spec fn awaits(log: Seq<Transaction>, p: int, q: int) -> bool {
    exists|obj: ObjId|
        #[trigger] log[p].access_set.contains(obj) && last_accessor(log.take(p), obj) == Some(q)
}

impl<S: CommitStore, T: Task<S::Value>> Runtime<S, T> {
    /// A worker's producer is an earlier task, so each job awaits only earlier jobs.
    proof fn lemma_acyclic(&self)
        ensures
            acyclic(self.jobs()),
    {
        let log = self.state().log();
        assert forall|p: int, q: int| 0 <= p < log.len() && #[trigger] awaits(log, p, q) implies 0
            <= q < p by {
            let obj = choose|obj: ObjId|
                #[trigger] log[p].access_set.contains(obj) && last_accessor(log.take(p), obj)
                    == Some(q);
            lemma_last_accessor(log.take(p), obj);
        }
    }
}

impl<S: CommitStore, T: Task<S::Value>> DeterministicRuntime<S, T> for Runtime<S, T> {
    open spec fn tasks(&self) -> Seq<T> {
        self.spawned_tasks()
    }

    open spec fn init_state(&self) -> IMap<ObjId, S::Value> {
        state_after(self.store_view(), self.state().auth_ids(), self.state().log(), 0)
    }

    open spec fn final_state(&self) -> IMap<ObjId, S::Value> {
        state_after(
            self.store_view(),
            self.state().auth_ids(),
            self.state().log(),
            self.state().log().len() as int,
        )
    }

    open spec fn wf(&self) -> bool {
        self.is_open() && self.handles_match_log()
    }

    /// Job `p` is the worker for log position `p`, whose handle has join index `p`.
    open spec fn jobs(&self) -> Jobs {
        let log = self.state().log();
        Jobs { count: log.len(), waits: |p: int, q: int| awaits(log, p, q) }
    }

    proof fn lemma_live(&self) {
        self.lemma_acyclic();
        lemma_joins_all(self.jobs());
    }

    /// Close registration and join tasks in log order.
    /// Its `Ok` result also certifies that every logged task completed.
    fn finish(&mut self) -> (out: Result<Vec<T::Output>, String>)
        ensures
            no_pool_job_panics() ==> out is Ok,
            out is Ok ==> self.state().is_closed() && self.state().log() == old(self).state().log()
                && self.state().completed() == log_task_ids(old(self).state().log()),
    {
        let mut handles = Vec::new();
        core::mem::swap(&mut handles, &mut self.handles);
        let ghost store = self.store_view();
        let tracked state = self.state.borrow_mut();
        let ghost log = state.log();
        let ghost auth_ids = state.auth_ids();
        let ghost jobs = handles@;
        proof {
            state.close();
            lemma_frontier(log, state.completed());
        }

        // Frontier induction: each join moves the frontier past the joined task.

        let tracked mut joins = Joins::new();
        let mut results = Vec::new();
        for handle in join: handles.into_iter()
            invariant
                join.seq() == jobs,
                jobs.len() == log.len(),
                old(self).state().log() == log,
                results.len() == join.index(),
                joins.count() == join.index(),
                state.wf(),
                state.is_closed(),
                state.log() == log,
                state.auth_ids() == auth_ids,
                forall|i: int|
                    0 <= i < jobs.len() ==> (#[trigger] jobs[i]).wf() && jobs[i].task_id()
                        == log[i].task_id && jobs[i].index() == i && state.registered_outputs(
                        jobs[i].task_id(),
                        jobs[i].outputs(),
                    ),
                join.index() <= frontier(log, state.completed()),
                // Each joined task returned its result and its worker's proof of committed writes.
                forall|i: int|
                    0 <= i < join.index() ==> results@[i] == (#[trigger] jobs[i]).result()
                        && jobs[i].committed(),
        {
            let ghost before = state.completed();
            proof {
                // Job `k` awaits only earlier jobs, which are behind the frontier and completed, so
                // its inputs have receipts.
                let k = join.index() as int;
                lemma_frontier(log, state.completed());
                old(self).lemma_acyclic();
                assert(forall|q: int| #[trigger]
                    awaits(log, k, q) ==> (old(self).jobs().waits)(k, q));
                state.lemma_inputs_published(k);
            }
            let value = match handle.join_with_state(Tracked(state), Tracked(&mut joins)) {
                Ok(value) => value,
                Err(error) => return Err(error),
            };
            results.push(value);
            proof {
                // Recording the joined task keeps the join index at or below the frontier.
                lemma_frontier_monotone(log, before, state.completed());
            }
        }
        proof {
            lemma_frontier(log, state.completed());
            // Joined tasks, in log order, give the sequential results and stored values.
            assert forall|i: int| 0 <= i < jobs.len() implies (#[trigger] jobs[i]).versions()
                == input_versions(log, i) && jobs[i].versions().dom().subset_of(auth_ids.dom()) by {
                jobs[i].lemma_input_versions(*state, i);
            }
            lemma_serial_values(store, auth_ids, log, jobs);
        }
        Ok(results)
    }
}

} // verus!
