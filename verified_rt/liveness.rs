//! Join tasks under a frontier invariant, then collect terminal permits for the completion theorem.
//! Eventual return also needs the scheduling and termination assumptions in `docs/verus-tcb.md`.
use super::pool::no_pool_job_panics;
use super::{collect_terminal_permit, TaskHandle, TerminalPermits, Vdc, VdcState};
use crate::framework::spec::sequential::{log_task_ids, sequential_execution, Transaction};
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

/// Complete a registered run, joining tasks in log order and collecting every terminal permit.
/// The returning result certifies all task IDs and serial object versions, not store values.
/// The caller supplies each registered object's terminal slot exactly once.
/// Handles and controller state belong to the same execution run, as required by `Vdc`.
/// This restriction is assumed; the contracts do not prove the origin of empty-access handles.
pub fn finish_run<T>(
    vdc: &mut Vdc,
    handles: Vec<TaskHandle<T>>,
    terminals: Vec<(ObjId, SeqNum)>,
    Tracked(state): Tracked<&mut VdcState>,
) -> (output: (Vec<T>, Tracked<TerminalPermits>))
    requires
        old(vdc).cells_match(*old(state)),
        old(state).wf(),
        !old(state).is_closed(),
        no_pool_job_panics(),
        // Handles cover the whole registration log in its order.
        handles.len() == old(state).log().len(),
        forall|i: int|
            0 <= i < handles.len() ==> (#[trigger] handles@[i]).wf() && handles@[i].task_id()
                == old(state).log()[i].task_id && old(state).registered_outputs(
                handles@[i].task_id(),
                handles@[i].outputs(),
            ),
        // Terminal slots cover each registered object once, at its final version.
        forall|i: int|
            0 <= i < terminals.len() ==> old(state).registered().contains_key(
                (#[trigger] terminals@[i]).0,
            ) && old(state).registered()[terminals@[i].0] == terminals@[i].1,
        forall|i: int, j: int|
            0 <= i < j < terminals.len() ==> (#[trigger] terminals@[i]).0 != (
            #[trigger] terminals@[j]).0,
        forall|obj: ObjId| #[trigger]
            old(state).registered().contains_key(obj) ==> exists|i: int|
                0 <= i < terminals.len() && (#[trigger] terminals@[i]).0 == obj,
    ensures
        vdc.cells_match(*state),
        vdc.next_id() == old(vdc).next_id(),
        state.wf(),
        state.is_closed(),
        state.log() == old(state).log(),
        state.registered() == old(state).registered(),
        state.completed() == log_task_ids(old(state).log()),
        state.terminal_matches(output.1@),
        state.final_state(output.1@) == sequential_execution(old(state).log()),
        output.0.len() == handles.len(),
{
    broadcast use vstd::seq::group_seq_lemmas;

    let ghost log = state.log();
    let ghost registered = state.registered();
    let ghost cells = state.cells();
    let ghost next_id = vdc.next_id();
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
            state.claimed_terminal_objects() == ISet::<ObjId>::empty(),
            vdc.cells_match(*state),
            vdc.next_id() == next_id,
            forall|i: int|
                0 <= i < jobs.len() ==> (#[trigger] jobs[i]).wf() && jobs[i].task_id()
                    == log[i].task_id && state.registered_outputs(
                    jobs[i].task_id(),
                    jobs[i].outputs(),
                ),
            join.index() <= frontier(log, state.completed()),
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
            vdc.cells_match(*state),
            vdc.next_id() == next_id,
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
        collect_terminal_permit(vdc, terminal.0, terminal.1, Tracked(state), Tracked(&mut permits));
    }

    // Full completion and terminal ownership discharge the existing safety theorem.
    proof {
        assert(state.claimed_terminal_objects() =~= registered.dom());
        state.finish(&permits);
    }
    (results, Tracked(permits))
}

} // verus!
