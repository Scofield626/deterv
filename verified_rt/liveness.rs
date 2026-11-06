//! Join tasks under a frontier invariant, then collect terminal permits for the completion theorem.
//! `finish` implements the top-level `DeterministicRuntime` statement for the registration log.
//! Eventual return also needs the scheduling and termination assumptions in `docs/verus-tcb.md`.
use super::pool::no_pool_job_panics;
use super::refinement::{handle_tasks, lemma_serial_values};
use super::runtime::Runtime;
use super::spec::{agrees, values_after_log};
use super::task::collect_terminal_permit;
use super::vdc::input_versions;
use super::{TaskHandle, TerminalPermits};
use crate::framework::spec::runtime::DeterministicRuntime;
use crate::framework::spec::sequential::{log_task_ids, sequential_execution, Transaction};
use crate::framework::spec::task::{sequential_outputs, TaskOutput, TaskSemantics};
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

impl<S: CommitStore, R> DeterministicRuntime<
    S::Value,
    (Vec<TaskHandle<S, R>>, Vec<(ObjId, SeqNum)>),
> for Runtime<S> {
    type Result = R;

    type Done = (Vec<R>, Tracked<TerminalPermits>);

    /// Handles cover the registration log in its order; terminal slots cover each registered
    /// object once, at its final version.
    open spec fn ready(&self, pending: (Vec<TaskHandle<S, R>>, Vec<(ObjId, SeqNum)>)) -> bool {
        let (handles, terminals) = pending;
        &&& self.wf()
        &&& !self.state().is_closed()
        &&& no_pool_job_panics()
        &&& handles.len() == self.state().log().len()
        &&& forall|i: int|
            0 <= i < handles.len() ==> self.spawned(#[trigger] handles@[i]) && handles@[i].task_id()
                == self.state().log()[i].task_id
        &&& forall|i: int|
            0 <= i < terminals.len() ==> self.state().registered().contains_key(
                (#[trigger] terminals@[i]).0,
            ) && self.state().registered()[terminals@[i].0] == terminals@[i].1
        &&& forall|i: int, j: int|
            0 <= i < j < terminals.len() ==> (#[trigger] terminals@[i]).0 != (
            #[trigger] terminals@[j]).0
        &&& forall|obj: ObjId| #[trigger]
            self.state().registered().contains_key(obj) ==> exists|i: int|
                0 <= i < terminals.len() && (#[trigger] terminals@[i]).0 == obj
    }

    /// Each object's value at its initial version.
    open spec fn initial(&self, pending: (Vec<TaskHandle<S, R>>, Vec<(ObjId, SeqNum)>)) -> IMap<
        ObjId,
        S::Value,
    > {
        values_after_log(self.store_view(), self.state().auth_ids(), self.state().log(), 0)
    }

    /// Each logged task's specification, in log order.
    open spec fn tasks(&self, pending: (Vec<TaskHandle<S, R>>, Vec<(ObjId, SeqNum)>)) -> Seq<
        TaskSemantics<S::Value, R>,
    > {
        handle_tasks(pending.0@)
    }

    open spec fn results(&self, done: (Vec<R>, Tracked<TerminalPermits>)) -> Seq<R> {
        done.0@
    }

    /// Each object's value at its final version; terminal permits hold those of accessed objects.
    open spec fn values(&self, done: (Vec<R>, Tracked<TerminalPermits>)) -> IMap<ObjId, S::Value> {
        values_after_log(
            self.store_view(),
            self.state().auth_ids(),
            self.state().log(),
            self.state().log().len() as int,
        )
    }

    /// Complete a registered run, joining tasks in log order and collecting every terminal permit.
    /// The returning result also certifies all task IDs and serial object versions.
    fn finish(&mut self, pending: (Vec<TaskHandle<S, R>>, Vec<(ObjId, SeqNum)>)) -> (output: (
        Vec<R>,
        Tracked<TerminalPermits>,
    ))
        ensures
            self.wf(),
            self.same_inputs(old(self)),
            self.state().is_closed(),
            self.state().log() == old(self).state().log(),
            self.state().registered() == old(self).state().registered(),
            self.state().completed() == log_task_ids(old(self).state().log()),
            self.state().terminal_matches(output.1@),
            self.state().final_state(output.1@) == sequential_execution(old(self).state().log()),
            output.0.len() == pending.0.len(),
    {
        broadcast use vstd::seq::group_seq_lemmas;

        let (handles, terminals) = pending;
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
                no_pool_job_panics(),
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
            results.push(handle.join_with_state(Tracked(state)).unwrap());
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
            assert(results@ =~= sequential_outputs(
                values_after_log(store, auth_ids, log, 0),
                handle_tasks(jobs),
            ).map_values(|o: TaskOutput<S::Value, R>| o.result));
        }

        // The last accessor's receipt lets collection take each final permit without waiting.
        let ghost slots = terminals@;
        let tracked mut permits = TerminalPermits::empty();
        for terminal in collect: terminals.into_iter()
            invariant
                collect.seq() == slots,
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
                        exists|i: int| 0 <= i < collect.index() && (#[trigger] slots[i]).0 == obj,
                ),
                forall|i: int|
                    0 <= i < slots.len() ==> registered.contains_key((#[trigger] slots[i]).0)
                        && registered[slots[i].0] == slots[i].1,
                forall|i: int, j: int|
                    0 <= i < j < slots.len() ==> (#[trigger] slots[i]).0 != (#[trigger] slots[j]).0,
                forall|obj: ObjId| #[trigger]
                    registered.contains_key(obj) ==> exists|i: int|
                        0 <= i < slots.len() && (#[trigger] slots[i]).0 == obj,
                forall|obj: ObjId| #[trigger]
                    registered.contains_key(obj) ==> state.receipt_slots().contains(
                        (obj, registered[obj]),
                    ),
        {
            proof {
                assert(vdc.pending().contains_key(terminal.0));
            }
            collect_terminal_permit(
                vdc,
                terminal.0,
                terminal.1,
                Tracked(state),
                Tracked(&mut permits),
            );
        }

        // Full completion and terminal ownership discharge the existing safety theorem.
        proof {
            assert(state.claimed_terminal_objects() =~= registered.dom());
            state.finish(&permits);
        }
        (results, Tracked(permits))
    }
}

} // verus!
