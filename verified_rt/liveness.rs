//! Join tasks under a frontier invariant, then collect terminal permits for the completion theorem.
//! `finish` implements the top-level `DeterministicRuntime` statement for the registration log.
//! Verus proves what a returning `finish` produces; eventual return also assumes fair scheduling
//! and that tasks and storage terminate.
use super::pool::propagate_panic;
use super::refinement::{handle_tasks, lemma_serial_values};
use super::runtime::Runtime;
use super::spec::{agrees, values_after_log};
use super::task::collect_terminal_permit;
use super::vdc::input_versions;
use super::TerminalPermits;
use crate::framework::spec::runtime::DeterministicRuntime;
use crate::framework::spec::sequential::{log_task_ids, sequential_execution, Transaction};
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

    /// Each object's value at the initial version.
    open spec fn init_state(&self) -> IMap<ObjId, S::Value> {
        values_after_log(self.store_view(), self.state().auth_ids(), self.state().log(), 0)
    }

    /// Each object's value at its version after every logged task.
    open spec fn final_state(&self) -> IMap<ObjId, S::Value> {
        values_after_log(
            self.store_view(),
            self.state().auth_ids(),
            self.state().log(),
            self.state().log().len() as int,
        )
    }

    open spec fn wf(&self) -> bool {
        self.is_open() && self.tracks()
    }

    /// Close registration, join tasks in log order, and collect every final permit.
    /// Its return also certifies all task IDs and serial object versions.
    fn finish(&mut self) -> (results: Vec<T::Output>)
        ensures
            self.state().is_closed(),
            self.state().log() == old(self).state().log(),
            self.state().completed() == log_task_ids(old(self).state().log()),
            self.state().terminal_matches(self.terminal_permits()),
            self.state().final_state(self.terminal_permits()) == sequential_execution(
                old(self).state().log(),
            ),
    {
        broadcast use vstd::seq::group_seq_lemmas;

        let mut handles = Vec::new();
        core::mem::swap(&mut handles, &mut self.handles);
        let ghost store = self.store_view();
        let ghost tasks = self.tasks@;
        let ghost objects = self.objects@;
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
                state.claimed_terminal_objects() == ISet::<ObjId>::empty(),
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
            state.lemma_prefix_published(log.len() as int);
            // Joined tasks, in log order, give the sequential results and stored values.
            assert forall|i: int| 0 <= i < jobs.len() implies (#[trigger] jobs[i]).versions()
                == input_versions(log, i) && jobs[i].versions().dom().subset_of(auth_ids.dom()) by {
                jobs[i].lemma_input_versions(*state, i);
            }
            lemma_serial_values(store, auth_ids, log, jobs);
            assert(handle_tasks(jobs) =~= task_semantics(tasks));
            assert(results@ =~= sequential_outputs(
                values_after_log(store, auth_ids, log, 0),
                handle_tasks(jobs),
            ).map_values(|o: TaskOutput<S::Value, T::Output>| o.result));
            // Before any claim, each registered object has a pending cell, so it has an authority.
            assert forall|obj: ObjId| #[trigger]
                registered.contains_key(obj) implies auth_ids.contains_key(obj) by {
                assert(vdc.pending().contains_key(obj));
            }
        }

        // The last accessor's receipt lets collection take each final permit without waiting.
        let tracked mut permits = TerminalPermits::empty();
        let mut i = 0;
        while i < self.objects.len()
            invariant
                self.objects@ == objects,
                0 <= i <= objects.len(),
                state.wf(),
                state.is_closed(),
                state.log() == log,
                state.registered() == registered,
                state.completed() == log_task_ids(log),
                state.auth_ids() == auth_ids,
                agrees(*vdc, *state, authorities),
                state.terminal_matches(permits),
                state.claimed_terminal_objects() == ISet::new(
                    |obj: ObjId|
                        registered.contains_key(obj) && exists|k: int|
                            0 <= k < i && #[trigger] objects[k] == obj,
                ),
                forall|k: int, l: int|
                    0 <= k < l < objects.len() ==> (#[trigger] objects[k]) != (#[trigger] objects[l]),
                forall|obj: ObjId| #[trigger] auth_ids.contains_key(obj) <==> objects.contains(obj),
                forall|obj: ObjId| #[trigger]
                    registered.contains_key(obj) ==> auth_ids.contains_key(obj),
                forall|obj: ObjId| #[trigger]
                    registered.contains_key(obj) ==> state.receipt_slots().contains(
                        (obj, registered[obj]),
                    ),
            decreases objects.len() - i,
        {
            let obj = self.objects[i];
            if vdc.is_pending(obj) {
                collect_terminal_permit(
                    vdc,
                    obj,
                    Ghost(registered[obj]),
                    Tracked(state),
                    Tracked(&mut permits),
                );
            }
            i += 1;
        }

        // Full completion and terminal ownership discharge the existing safety theorem.
        proof {
            assert(state.claimed_terminal_objects() =~= registered.dom());
            state.finish(&permits);
        }
        self.permits = Tracked(permits);
        results
    }
}

} // verus!
