//! Final version equality from access counts and task completion.
//!
//! `VdcState::finish` derives these premises from registration history
//! and harvested permits, then uses the version lemma below.
use super::sequential::{
    lemma_execution_state_ext_eq, lemma_seq_exec_version_is_access_count,
    lemma_sequential_execution_executed_tasks,
};
use crate::framework::spec::sequential::*;
use crate::framework::types::*;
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

} // verus!
