//! Final version equality and conditional value induction.
//!
//! `TrustedVdcState::finish` derives version counts and task completion from
//! registration history and harvested permits, then uses the version lemma below.
//! The value theorem separately assumes predecessor delivery and deterministic evaluation.
use super::spec::sequential::*;
use super::spec::values::*;
use super::types::*;
use vstd::prelude::*;
use vstd::seq::Seq;

verus! {

/// Each harvested version equals the initial version plus the log's access count.
/// `TrustedVdcState::finish` establishes this premise from history and terminal permits.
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

/// Induct on reference-log position; each input depends only on earlier accessors.
pub proof fn lemma_inputs_match_reference<V>(
    log: Seq<Transaction>,
    initial: Map<ObjId, V>,
    evaluate: TaskEvaluation<V>,
    inputs: TaskInputs<V>,
    i: int,
)
    requires
        predecessor_delivery(log, initial, evaluate, inputs),
        0 <= i < log.len(),
    ensures
        observed_inputs(log, inputs, i) == reference_inputs(
            log.take(i),
            log[i].access_set,
            initial,
            evaluate,
        ),
    decreases i,
{
    broadcast use vstd::seq::group_seq_axioms;

    assert forall|obj: ObjId| log[i].access_set.contains(obj) implies #[trigger] inputs(i, obj)
        == reference_value(log.take(i), initial, evaluate, obj) by {
        lemma_last_accessor(log.take(i), obj);
        lemma_reference_last_accessor(log.take(i), initial, evaluate, obj);
        if let Some(p) = last_accessor(log.take(i), obj) {
            lemma_inputs_match_reference(log, initial, evaluate, inputs, p);
            assert(log.take(i).take(p) =~= log.take(p));
        }
    }
    assert(observed_inputs(log, inputs, i) =~= reference_inputs(
        log.take(i),
        log[i].access_set,
        initial,
        evaluate,
    ));
}

/// Conditional value theorem for a complete execution with predecessor delivery.
/// The runtime-to-premise argument remains documented in `docs/task-semantics.md`.
pub proof fn theorem_final_value_refinement<V>(
    log: Seq<Transaction>,
    initial: Map<ObjId, V>,
    evaluate: TaskEvaluation<V>,
    inputs: TaskInputs<V>,
)
    requires
        predecessor_delivery(log, initial, evaluate, inputs),
    ensures
        forall|obj: ObjId| #[trigger]
            completed_value(log, initial, evaluate, inputs, obj) == reference_value(
                log,
                initial,
                evaluate,
                obj,
            ),
{
    assert forall|obj: ObjId| #[trigger]
        completed_value(log, initial, evaluate, inputs, obj) == reference_value(
            log,
            initial,
            evaluate,
            obj,
        ) by {
        lemma_last_accessor(log, obj);
        lemma_reference_last_accessor(log, initial, evaluate, obj);
        if let Some(p) = last_accessor(log, obj) {
            lemma_inputs_match_reference(log, initial, evaluate, inputs, p);
        }
    }
}

} // verus!
