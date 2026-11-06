//! Join tasks in log order under a frontier invariant.
//! `finish` implements the top-level `DeterministicRuntime` statement for the registration log.
//! Verus proves what a returning `finish` produces; eventual return also assumes fair scheduling
//! and that tasks and storage terminate.
use super::pool::propagate_panic;
use super::refinement::{handle_tasks, lemma_serial_values};
use super::runtime::Runtime;
use super::spec::{agrees, state_after};
use super::vdc::input_versions;
use crate::framework::spec::runtime::DeterministicRuntime;
use crate::framework::spec::sequential::{log_task_ids, Transaction};
use crate::framework::spec::task::{sequential_outputs, task_semantics, Task, TaskOutput};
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

impl<S: CommitStore, T: Task<S::Value>> DeterministicRuntime<S::Value, T> for Runtime<S, T> {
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

    /// Close registration and join tasks in log order.
    /// Its return also certifies that every logged task completed.
    fn finish(&mut self) -> (results: Vec<T::Output>)
        ensures
            self.state().is_closed(),
            self.state().log() == old(self).state().log(),
            self.state().completed() == log_task_ids(old(self).state().log()),
    {
        broadcast use vstd::seq::group_seq_lemmas;

        let mut handles = Vec::new();
        core::mem::swap(&mut handles, &mut self.handles);
        let ghost store = self.store_view();
        let vdc = &mut self.vdc;
        let tracked state = self.state.borrow_mut();
        let ghost authorities = self.authorities@;
        let ghost log = state.log();
        let ghost registered = state.registered();
        let ghost cells = state.cells();
        let ghost auth_ids = state.auth_ids();
        let ghost jobs = handles@;
        proof {
            vdc.close(state);
            lemma_frontier(log, state.completed());
        }

        // Frontier induction: each join moves the frontier past the joined task.
        let mut results = Vec::new();
        for handle in join: handles.into_iter()
            invariant
                join.seq() == jobs,
                jobs.len() == log.len(),
                results.len() == join.index(),
                state.wf(),
                state.is_closed(),
                state.log() == log,
                state.registered() == registered,
                state.cells() == cells,
                state.auth_ids() == auth_ids,
                agrees(*vdc, *state, authorities),
                forall|i: int|
                    0 <= i < jobs.len() ==> (#[trigger] jobs[i]).wf() && jobs[i].task_id()
                        == log[i].task_id && state.registered_outputs(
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
                // Frontier progress, checked part: every earlier task completed, so this task's inputs have receipts.
                lemma_frontier(log, state.completed());
                state.lemma_prefix_published(join.index());
            }
            let value = match handle.join_with_state(Tracked(state)) {
                Ok(value) => value,
                Err(error) => propagate_panic(error),
            };
            results.push(value);
            proof {
                // Recording the joined task keeps the join index at or below the frontier.
                lemma_frontier_monotone(log, before, state.completed());
            }
        }
        proof {
            lemma_frontier(log, state.completed());
            assert(state.completed() =~= log_task_ids(log));
            // Joined tasks, in log order, give the sequential results and stored values.
            assert forall|i: int| 0 <= i < jobs.len() implies (#[trigger] jobs[i]).versions()
                == input_versions(log, i) && jobs[i].versions().dom().subset_of(auth_ids.dom()) by {
                jobs[i].lemma_input_versions(*state, i);
            }
            lemma_serial_values(store, auth_ids, log, jobs);
            assert(results@ =~= sequential_outputs(
                state_after(store, auth_ids, log, 0),
                task_semantics(handle_tasks(jobs)),
            ).map_values(|o: TaskOutput<S::Value, T::Output>| o.result));
        }
        results
    }
}

} // verus!
