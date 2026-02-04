// Copyright (c) Mysten Labs, Inc.
// SPDX-License-Identifier: Apache-2.0
//! Global Lifting Lemma (Phase 2)
//!
//! This module proves the global lifting lemma: per-object local properties
//! compose to the global refinement theorem.
//!
//! # Key Insight
//!
//! The VDC maintains local properties for each object independently:
//! - Version monotonicity: versions always increase
//! - Next-writer uniqueness: one task per (obj, version)
//! - Dependency ordering: prior writers complete before current writer
//!
//! These local properties *lift* to:
//! - Global determinism: execution order determined by log order
//! - Refinement: concurrent execution ≡ sequential execution
use super::concurrent_map::ConcurrentMapSpec;
use super::get_prior_deps::DependencyControllerSpec;
use super::next_writer::{has_capability_for_key, next_writer_monotone};
use super::refinement::{
    abstraction, completed_tasks_match_prefix, lemma_abstraction_well_formed_from_log,
    lemma_log_task_ids_take, log_prefix_task_ids, map_matches_log_prefix, refinement_invariant,
};
use super::sequential_model::{
    lemma_execution_state_ext_eq, lemma_log_well_formed_prefix,
    lemma_sequential_execution_executed_tasks, lemma_sequential_execution_take_step,
    lemma_sequential_execution_well_formed, lemma_sequential_step_get_version, log_well_formed,
    sequential_execution, ExecutionState, Transaction,
};
use super::task_ordering::TaskState;
use super::types::*;
use vstd::map::Map;
use vstd::prelude::*;
use vstd::seq::Seq;
use vstd::set::Set;

verus! {

// =============================================================================
// PER-OBJECT PROPERTIES
// =============================================================================
/// Per-object property: Version ordering respects log order.
///
/// For a single object, if transaction T1 appears before T2 in the log
/// and both touch the object, then T1's version < T2's version.
pub open spec fn per_object_version_order(obj_id: ObjId, log: Seq<Transaction>) -> bool {
    forall|i: int, j: int|
        #![trigger log[i].writes_object(obj_id), log[j].writes_object(obj_id)]
        (0 <= i < j < log.len() && log[i].writes_object(obj_id) && log[j].writes_object(obj_id))
            ==> log[i].next_version.value < log[j].next_version.value
}

/// Per-object property: The committed version matches the log.
///
/// The current committed version for an object equals the next_version
/// of the last completed transaction that touched it.
pub open spec fn per_object_committed_version_matches(
    obj_id: ObjId,
    dep_controller: DependencyControllerSpec,
    task_state: TaskState,
    log: Seq<Transaction>,
    executed_prefix_len: int,
) -> bool {
    // Find the last transaction in executed prefix that touches obj_id
    let last_writer_idx = last_writer_in_prefix(obj_id, log, executed_prefix_len);

    // If no writer exists, version is initial
    // Otherwise, version equals that transaction's next_version
    if last_writer_idx < 0 {
        abstraction(dep_controller, task_state).get_version(obj_id) == SeqNum {
            value: INITIAL_VERSION,
        }
    } else {
        abstraction(dep_controller, task_state).get_version(obj_id)
            == log[last_writer_idx].next_version
    }
}

/// Helper: Find the index of the last transaction writing to obj_id in log[0..prefix_len].
/// Returns -1 if no such transaction exists.
pub open spec fn last_writer_in_prefix(
    obj_id: ObjId,
    log: Seq<Transaction>,
    prefix_len: int,
) -> int {
    // Abstract specification using choose
    if exists|i: int|
        0 <= i < prefix_len && log[i].writes_object(
            obj_id,
        )
        // i is the last (no later writer exists)
         && forall|j: int| (i < j < prefix_len) ==> !log[j].writes_object(obj_id) {
        choose|i: int|
            0 <= i < prefix_len && log[i].writes_object(obj_id) && forall|j: int|
                (i < j < prefix_len) ==> !log[j].writes_object(obj_id)
    } else {
        -1i64 as int
    }
}

/// Step lemma for last_writer_in_prefix.
pub proof fn lemma_last_writer_in_prefix_step(obj_id: ObjId, log: Seq<Transaction>, prefix_len: int)
    requires
        0 < prefix_len <= log.len(),
    ensures
        if log[prefix_len - 1].writes_object(obj_id) {
            last_writer_in_prefix(obj_id, log, prefix_len) == prefix_len - 1
        } else {
            last_writer_in_prefix(obj_id, log, prefix_len) == last_writer_in_prefix(
                obj_id,
                log,
                prefix_len - 1,
            )
        },
{
    // Follows from the definition of last_writer_in_prefix.
}

/// Sequential execution's get_version matches last_writer_in_prefix.
pub proof fn lemma_sequential_execution_get_version_last_writer(
    obj_id: ObjId,
    log: Seq<Transaction>,
    prefix_len: int,
)
    requires
        0 <= prefix_len <= log.len(),
    ensures
        sequential_execution(log.take(prefix_len as int)).get_version(obj_id)
            == if last_writer_in_prefix(obj_id, log, prefix_len) < 0 {
            SeqNum { value: INITIAL_VERSION }
        } else {
            log[last_writer_in_prefix(obj_id, log, prefix_len)].next_version
        },
    decreases prefix_len,
{
    if prefix_len == 0 {
        assert(sequential_execution(log.take(0)) == ExecutionState::init());
    } else {
        lemma_sequential_execution_get_version_last_writer(obj_id, log, prefix_len - 1);
        lemma_last_writer_in_prefix_step(obj_id, log, prefix_len);
        let last_txn = log[prefix_len - 1];
        let prefix_state = sequential_execution(log.take((prefix_len - 1) as int));
        let seq_state = sequential_execution(log.take(prefix_len as int));
        lemma_sequential_execution_take_step(log, prefix_len - 1);

        if last_txn.writes_object(obj_id) {
            lemma_sequential_step_get_version(prefix_state, last_txn, obj_id);
            assert(seq_state.get_version(obj_id) == last_txn.next_version);
        } else {
            lemma_sequential_step_get_version(prefix_state, last_txn, obj_id);
            assert(seq_state.get_version(obj_id) == prefix_state.get_version(obj_id));
        }
    }
}

// =============================================================================
// LIFTING LEMMA
// =============================================================================
/// The global lifting theorem.
///
/// If per-object properties hold for all objects,
/// then the global refinement theorem holds.
pub open spec fn all_per_object_properties_hold(
    dep_controller: DependencyControllerSpec,
    task_state: TaskState,
    log: Seq<Transaction>,
    executed_prefix_len: int,
) -> bool {
    forall|obj: ObjId|
        per_object_committed_version_matches(
            obj,
            dep_controller,
            task_state,
            log,
            executed_prefix_len,
        )
}

/// Lemma: Per-object properties lift to global refinement.
///
/// This is THE key lemma of Phase 2.
pub proof fn lemma_per_object_properties_lift_to_refinement(
    dep_controller: DependencyControllerSpec,
    task_state: TaskState,
    log: Seq<Transaction>,
    executed_prefix_len: int,
)
    requires
// Log is well-formed

        log_well_formed(log),
        // Prefix length is valid
        0 <= executed_prefix_len <= log.len(),
        // Completed tasks exactly match the log prefix
        completed_tasks_match_prefix(task_state, log, executed_prefix_len),
        // Map matches the log prefix and is finite
        dep_controller.obj_task_map.contents.dom().finite(),
        map_matches_log_prefix(dep_controller.obj_task_map.contents, log, executed_prefix_len),
        // Per-object properties hold
        all_per_object_properties_hold(dep_controller, task_state, log, executed_prefix_len),
        // Task ordering preserved
        task_state.ordering_preserved(),
    ensures
// Global refinement holds

        refinement_invariant(dep_controller, task_state, log, executed_prefix_len),
{
    let abs_state = abstraction(dep_controller, task_state);
    let seq_state = sequential_execution(log.take(executed_prefix_len as int));

    // Executed tasks equality
    lemma_sequential_execution_executed_tasks(log.take(executed_prefix_len as int));
    lemma_log_task_ids_take(log, executed_prefix_len);
    assert(abs_state.executed_tasks == task_state.completed_tasks);
    assert(task_state.completed_tasks == log_prefix_task_ids(log, executed_prefix_len));
    assert(seq_state.executed_tasks == log_prefix_task_ids(log, executed_prefix_len));

    // Well-formedness for extensional equality
    lemma_abstraction_well_formed_from_log(dep_controller, task_state, log, executed_prefix_len);
    lemma_log_well_formed_prefix(log, executed_prefix_len);
    lemma_sequential_execution_well_formed(log.take(executed_prefix_len as int));

    // Version equality for each object
    assert forall|obj: ObjId| abs_state.get_version(obj) == seq_state.get_version(obj) by {
        let last_idx = last_writer_in_prefix(obj, log, executed_prefix_len);
        lemma_sequential_execution_get_version_last_writer(obj, log, executed_prefix_len);
        if last_idx < 0 {
            assert(per_object_committed_version_matches(
                obj,
                dep_controller,
                task_state,
                log,
                executed_prefix_len,
            ));
            assert(abs_state.get_version(obj) == SeqNum { value: INITIAL_VERSION });
            assert(seq_state.get_version(obj) == SeqNum { value: INITIAL_VERSION });
        } else {
            assert(per_object_committed_version_matches(
                obj,
                dep_controller,
                task_state,
                log,
                executed_prefix_len,
            ));
            assert(abs_state.get_version(obj) == log[last_idx].next_version);
            assert(seq_state.get_version(obj) == log[last_idx].next_version);
        }
    }

    lemma_execution_state_ext_eq(abs_state, seq_state);
    assert(refinement_invariant(dep_controller, task_state, log, executed_prefix_len));
}

// =============================================================================
// DETERMINISM THEOREM
// =============================================================================
/// The main theorem: Deterministic execution equals sequential execution.
///
/// When the entire log is executed (all transactions completed),
/// the final state equals sequential execution of the log.
pub open spec fn full_execution_complete(task_state: TaskState, log: Seq<Transaction>) -> bool {
    completed_tasks_match_prefix(task_state, log, log.len() as int)
}

/// Theorem: Deterministic Execution Refinement
///
/// When all transactions in the log have completed, the concurrent
/// execution state refines to (equals) the sequential execution.
pub proof fn theorem_deterministic_execution(
    dep_controller: DependencyControllerSpec,
    task_state: TaskState,
    log: Seq<Transaction>,
)
    requires
        log_well_formed(log),
        full_execution_complete(task_state, log),
        task_state.ordering_preserved(),
        dep_controller.obj_task_map.contents.dom().finite(),
        map_matches_log_prefix(dep_controller.obj_task_map.contents, log, log.len() as int),
        all_per_object_properties_hold(dep_controller, task_state, log, log.len() as int),
    ensures
        abstraction(dep_controller, task_state) == sequential_execution(log),
{
    lemma_per_object_properties_lift_to_refinement(
        dep_controller,
        task_state,
        log,
        log.len() as int,
    );

    // refinement_invariant implies:
    // abstraction(...) == sequential_execution(log.take(log.len()))
    //
    // And log.take(log.len()) == log, so:
    // abstraction(...) == sequential_execution(log)
    assert(abstraction(dep_controller, task_state) == sequential_execution(
        log.take(log.len() as int),
    ));
    assert(log.take(log.len() as int) == log);
    assert(abstraction(dep_controller, task_state) == sequential_execution(log));
}

// =============================================================================
// COROLLARIES
// =============================================================================
/// Corollary: Any two complete executions of the same log produce the same state.
pub proof fn corollary_execution_determinism(
    dep_controller1: DependencyControllerSpec,
    task_state1: TaskState,
    dep_controller2: DependencyControllerSpec,
    task_state2: TaskState,
    log: Seq<Transaction>,
)
    requires
        log_well_formed(log),
        full_execution_complete(task_state1, log),
        full_execution_complete(task_state2, log),
        task_state1.ordering_preserved(),
        task_state2.ordering_preserved(),
        dep_controller1.obj_task_map.contents.dom().finite(),
        dep_controller2.obj_task_map.contents.dom().finite(),
        map_matches_log_prefix(dep_controller1.obj_task_map.contents, log, log.len() as int),
        map_matches_log_prefix(dep_controller2.obj_task_map.contents, log, log.len() as int),
        all_per_object_properties_hold(dep_controller1, task_state1, log, log.len() as int),
        all_per_object_properties_hold(dep_controller2, task_state2, log, log.len() as int),
    ensures
        abstraction(dep_controller1, task_state1) == abstraction(dep_controller2, task_state2),
{
    theorem_deterministic_execution(dep_controller1, task_state1, log);
    theorem_deterministic_execution(dep_controller2, task_state2, log);
    // Both equal sequential_execution(log), hence equal each other
}

/// Corollary: Concurrent execution is observationally equivalent to sequential.
///
/// For any observer that only looks at final object versions and completed tasks,
/// concurrent execution is indistinguishable from sequential execution.
pub proof fn corollary_observational_equivalence(
    dep_controller: DependencyControllerSpec,
    task_state: TaskState,
    log: Seq<Transaction>,
)
    requires
        log_well_formed(log),
        full_execution_complete(task_state, log),
        task_state.ordering_preserved(),
        dep_controller.obj_task_map.contents.dom().finite(),
        map_matches_log_prefix(dep_controller.obj_task_map.contents, log, log.len() as int),
        all_per_object_properties_hold(dep_controller, task_state, log, log.len() as int),
    ensures
// The abstraction (observable state) equals sequential execution

        abstraction(dep_controller, task_state) == sequential_execution(log),
{
    theorem_deterministic_execution(dep_controller, task_state, log);
}

} // verus!
