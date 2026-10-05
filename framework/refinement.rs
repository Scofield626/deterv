//! Version refinement and conditional value induction.
//!
//! The abstraction function is a trivial projection — `DepState.head` *is*
//! the sequential model's `object_versions`, and `completed_tasks` maps
//! directly.  The lifting lemma and determinism theorem compose per-object
//! properties into the global result.
//! The value theorem separately assumes predecessor delivery and deterministic evaluation.
use super::spec::sequential::*;
use super::spec::values::*;
use super::spec::versions::head_version;
use super::types::*;
use vstd::prelude::*;
use vstd::seq::Seq;

verus! {

// =============================================================================
// ABSTRACTION FUNCTION
// =============================================================================
/// Direct projection: DepState → ExecutionState.
///
/// No extra computation needed — head *is* object_versions.
pub open spec fn abstraction(dep_state: DepState) -> ExecutionState {
    ExecutionState { object_versions: dep_state.head, executed_tasks: dep_state.completed_tasks }
}

// =============================================================================
// PER-OBJECT PROPERTIES
// =============================================================================
/// Per-object property: the committed version for `obj` in the ghost state
/// matches the version produced by sequential execution of the log.
pub open spec fn per_object_version_correct(
    dep_state: DepState,
    log: Seq<Transaction>,
    obj: ObjId,
) -> bool {
    abstraction(dep_state).get_version(obj) == sequential_execution(log).get_version(obj)
}

// =============================================================================
// LIFTING LEMMA
// =============================================================================
/// Per-object lifting: if every object's version matches, the whole state matches.
pub proof fn lemma_per_object_lifting(dep_state: DepState, log: Seq<Transaction>)
    requires
        log_well_formed(log),
        dep_state.completed_tasks == log_task_ids(log),
        abstraction(dep_state).well_formed(),
        sequential_execution(log).well_formed(),
        forall|obj: ObjId| per_object_version_correct(dep_state, log, obj),
    ensures
        abstraction(dep_state) == sequential_execution(log),
{
    let abs_state = abstraction(dep_state);
    let seq_state = sequential_execution(log);

    lemma_sequential_execution_executed_tasks(log);

    assert(abs_state.executed_tasks == seq_state.executed_tasks) by {
        assert(abs_state.executed_tasks == dep_state.completed_tasks);
        assert(dep_state.completed_tasks == log_task_ids(log));
        assert(seq_state.executed_tasks == log_task_ids(log));
    }

    assert forall|obj: ObjId| abs_state.get_version(obj) == seq_state.get_version(obj) by {
        assert(per_object_version_correct(dep_state, log, obj));
    }

    lemma_execution_state_ext_eq(abs_state, seq_state);
}

// =============================================================================
// DETERMINISM THEOREM
// =============================================================================
/// Main theorem: if per-object versions are correct and completed tasks match
/// the log, then the ghost state refines to sequential execution.
pub proof fn theorem_deterministic_execution(dep_state: DepState, log: Seq<Transaction>)
    requires
        log_well_formed(log),
        dep_state.completed_tasks == log_task_ids(log),
        abstraction(dep_state).well_formed(),
        sequential_execution(log).well_formed(),
        forall|obj: ObjId| per_object_version_correct(dep_state, log, obj),
    ensures
        abstraction(dep_state) == sequential_execution(log),
{
    lemma_per_object_lifting(dep_state, log);
}

// =============================================================================
// RUNTIME ↔ LOG BRIDGE
// =============================================================================
/// Each harvested version equals the initial version plus the log's access count.
/// `TrustedVdcState::finish` derives this fact from private registration history and
/// terminal permits before invoking the algebraic refinement lemmas below.
pub open spec fn head_matches_access_counts(final_dep: DepState, log: Seq<Transaction>) -> bool {
    forall|obj: ObjId|
        #![auto]
        INITIAL_VERSION + access_count(log, obj) <= MAX_VERSION ==> head_version(
            final_dep.head,
            obj,
        ).value == INITIAL_VERSION + access_count(log, obj)
}

/// The runtime's per-object committed versions equal the sequential model's,
/// given the runtime↔log correspondence (`head_matches_access_counts`) and a
/// per-object no-overflow bound.
///
/// This speaks only about per-object versions (object *values* are out of scope:
/// `store.apply` is `external_body`). It needs only the version premise — not
/// `completed_tasks` — so it does not depend on which empty-access tasks ran.
pub proof fn lemma_runtime_version_refines_sequential(final_dep: DepState, log: Seq<Transaction>)
    requires
        forall|obj: ObjId| #![auto] INITIAL_VERSION + access_count(log, obj) <= MAX_VERSION,
        head_matches_access_counts(final_dep, log),
    ensures
        forall|obj: ObjId|
            abstraction(final_dep).get_version(obj) == sequential_execution(log).get_version(obj),
{
    assert forall|obj: ObjId|
        abstraction(final_dep).get_version(obj) == sequential_execution(log).get_version(obj) by {
        lemma_seq_exec_version_is_access_count(log, obj);
        // premise: head_version(final_dep.head, obj).value == INITIAL + access_count(log, obj)
        // lemma:   sequential_execution(log).get_version(obj).value == INITIAL + access_count(log, obj)
        // abstraction(final_dep).get_version(obj) == head_version(final_dep.head, obj)
        assert(abstraction(final_dep).get_version(obj) == head_version(final_dep.head, obj));
        assert(abstraction(final_dep).get_version(obj).value == sequential_execution(
            log,
        ).get_version(obj).value);
    }
}

/// Full `ExecutionState` equality: adds the completion premise
/// (`completed_tasks == log_task_ids(log)`) and well-formedness to the version
/// result, then chains `theorem_deterministic_execution`. The completion premise
/// also covers empty-access tasks, which have no terminal-permit witness; the
/// version side comes from `lemma_runtime_version_refines_sequential`.
pub proof fn lemma_runtime_refines_sequential(final_dep: DepState, log: Seq<Transaction>)
    requires
        log_well_formed(log),
        final_dep.completed_tasks == log_task_ids(log),
        abstraction(final_dep).well_formed(),
        sequential_execution(log).well_formed(),
        forall|obj: ObjId| #![auto] INITIAL_VERSION + access_count(log, obj) <= MAX_VERSION,
        head_matches_access_counts(final_dep, log),
    ensures
        abstraction(final_dep) == sequential_execution(log),
{
    lemma_runtime_version_refines_sequential(final_dep, log);
    assert forall|obj: ObjId| per_object_version_correct(final_dep, log, obj) by {
        assert(abstraction(final_dep).get_version(obj) == sequential_execution(log).get_version(
            obj,
        ));
    }
    theorem_deterministic_execution(final_dep, log);
}

// =============================================================================
// TOP THEOREM
// =============================================================================
// The public runtime theorem is `verified_rt::vdc::TrustedVdcState::finish`.
// Its exclusive history derives the count and completion correspondence used
// by the algebraic lemmas in this module.
// =============================================================================
// COROLLARIES
// =============================================================================
/// Any two complete executions of the same log produce the same state.
pub proof fn corollary_execution_determinism(
    dep_state1: DepState,
    dep_state2: DepState,
    log: Seq<Transaction>,
)
    requires
        log_well_formed(log),
        dep_state1.completed_tasks == log_task_ids(log),
        dep_state2.completed_tasks == log_task_ids(log),
        abstraction(dep_state1).well_formed(),
        abstraction(dep_state2).well_formed(),
        sequential_execution(log).well_formed(),
        forall|obj: ObjId| per_object_version_correct(dep_state1, log, obj),
        forall|obj: ObjId| per_object_version_correct(dep_state2, log, obj),
    ensures
        abstraction(dep_state1) == abstraction(dep_state2),
{
    theorem_deterministic_execution(dep_state1, log);
    theorem_deterministic_execution(dep_state2, log);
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
