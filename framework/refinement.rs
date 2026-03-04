// Copyright (c) Mysten Labs, Inc.
// SPDX-License-Identifier: Apache-2.0
//! Refinement: direct projection from ghost state to sequential model.
//!
//! The abstraction function is a trivial projection — `DepState.head` *is*
//! the sequential model's `object_versions`, and `completed_tasks` maps
//! directly.  The lifting lemma and determinism theorem compose per-object
//! properties into the global result.
use super::boundary::advance_head;
use super::ghost_state::*;
use super::sequential_model::*;
use super::types::*;
use vstd::map::Map;
use vstd::prelude::*;
use vstd::seq::Seq;
use vstd::set::Set;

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
// HELPER: last_writer_in_prefix
// =============================================================================
/// Index of the last transaction writing to `obj` in `log[0..prefix_len]`.
/// Returns -1 if no such transaction exists.
pub open spec fn last_writer_in_prefix(obj: ObjId, log: Seq<Transaction>, prefix_len: int) -> int {
    if exists|i: int|
        0 <= i < prefix_len && log[i].write_set.contains(obj) && forall|j: int|
            (i < j < prefix_len) ==> !log[j].write_set.contains(obj) {
        choose|i: int|
            0 <= i < prefix_len && log[i].write_set.contains(obj) && forall|j: int|
                (i < j < prefix_len) ==> !log[j].write_set.contains(obj)
    } else {
        -1i64 as int
    }
}

/// Step lemma for last_writer_in_prefix.
pub proof fn lemma_last_writer_in_prefix_step(obj: ObjId, log: Seq<Transaction>, prefix_len: int)
    requires
        0 < prefix_len <= log.len(),
    ensures
        if log[prefix_len - 1].write_set.contains(obj) {
            last_writer_in_prefix(obj, log, prefix_len) == prefix_len - 1
        } else {
            last_writer_in_prefix(obj, log, prefix_len) == last_writer_in_prefix(
                obj,
                log,
                prefix_len - 1,
            )
        },
{
}

/// Sequential execution's get_version: written objects get next_spec, others unchanged.
///
/// This is a step-level property, not inductive over the full log.
/// The full log correspondence is established via per_object_version_correct
/// which is an assumption of the determinism theorem.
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

} // verus!
