//! Final version equality and conditional task-value refinement.
//!
//! `VdcState::finish` derives these premises from registration history
//! and harvested permits, then uses the version lemma below.
//! The value lemma requires invocation contracts and agreement with prior writes.
use super::spec::sequential::*;
use super::spec::task::*;
use super::types::*;
use vstd::prelude::*;
use vstd::seq::Seq;

verus! {

/// Each harvested version equals the initial version plus the log's access count.
/// `VdcState::finish` establishes this premise from history and terminal permits.
pub open spec fn head_matches_access_counts(
    final_state: ExecutionState,
    log: Seq<Transaction>,
) -> bool {
    forall|obj: ObjId|
        #![auto]
        INITIAL_VERSION + access_count(log, obj) <= MAX_VERSION ==> final_state.get_version(
            obj,
        ).value == INITIAL_VERSION + access_count(log, obj)
}

/// Counts and completed-task IDs determine the final sequential version state.
/// This algebraic lemma does not establish runtime ordering or store-value equality.
/// Completion includes empty-access tasks, which have no terminal-permit witness.
pub proof fn lemma_runtime_refines_sequential(final_state: ExecutionState, log: Seq<Transaction>)
    requires
        final_state.executed_tasks == log_task_ids(log),
        final_state.well_formed(),
        sequential_execution(log).well_formed(),
        forall|obj: ObjId| #![auto] INITIAL_VERSION + access_count(log, obj) <= MAX_VERSION,
        head_matches_access_counts(final_state, log),
    ensures
        final_state == sequential_execution(log),
{
    assert forall|obj: ObjId| #[trigger]
        final_state.get_version(obj) == sequential_execution(log).get_version(obj) by {
        lemma_seq_exec_version_is_access_count(log, obj);
    }
    lemma_sequential_execution_executed_tasks(log);
    lemma_execution_state_ext_eq(final_state, sequential_execution(log));
}

/// Valid task invocations produce the reference results and exact ordered write batches.
/// A runtime must separately connect these records to its actual callbacks and storage operations.
pub proof fn lemma_task_value_refinement<V, R>(
    initial: IMap<ObjId, V>,
    tasks: Seq<TaskSemantics<V, R>>,
    executions: Seq<TaskExecution<V, R>>,
)
    requires
        valid_executions(initial, tasks, executions),
    ensures
        execution_outputs(executions) == sequential_outputs(initial, tasks),
        apply_outputs(initial, execution_outputs(executions)) == apply_outputs(
            initial,
            sequential_outputs(initial, tasks),
        ),
    decreases executions.len(),
{
    if executions.len() == 0 {
        assert(execution_outputs(executions) =~= Seq::empty());
    } else {
        let prefix = executions.drop_last();
        let task_prefix = tasks.drop_last();
        assert forall|i: int| 0 <= i < prefix.len() implies #[trigger] prefix.take(i)
            == executions.take(i) by {};
        lemma_task_value_refinement(initial, task_prefix, prefix);
        let last = executions.last();
        let values = apply_outputs(initial, execution_outputs(prefix));
        assert(executions.take(executions.len() as int - 1) == prefix);
        assert(agrees_on(last.inputs, values, last.reads));
        assert(last.output == tasks.last()(values));
        assert(execution_outputs(executions) =~= execution_outputs(prefix).push(last.output));
    }
}

} // verus!
