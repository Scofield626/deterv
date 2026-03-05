// Copyright (c) Mysten Labs, Inc.
// SPDX-License-Identifier: Apache-2.0
//! Refinement: direct projection from ghost state to sequential model.
//!
//! The abstraction function is a trivial projection — `DepState.head` *is*
//! the sequential model's `object_versions`, and `completed_tasks` maps
//! directly.  The lifting lemma and determinism theorem compose per-object
//! properties into the global result.
use super::boundary::{advance_head, head_version};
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
// INDUCTIVE PROOF OVER N TASKS
// =============================================================================
/// A `DepState` is consistent with a log prefix of length `n` when
/// the head matches `sequential_execution(log.take(n))` for every object
/// and the completed tasks match the log task IDs.
pub open spec fn state_matches_log_prefix(
    dep_state: DepState,
    log: Seq<Transaction>,
    n: int,
) -> bool {
    &&& 0 <= n <= log.len()
    &&& dep_state.completed_tasks == log_task_ids(log.take(n))
    &&& forall|obj: ObjId| per_object_version_correct_at(dep_state, log, n, obj)
}

/// Per-object version matches sequential execution of log prefix `log.take(n)`.
pub open spec fn per_object_version_correct_at(
    dep_state: DepState,
    log: Seq<Transaction>,
    n: int,
    obj: ObjId,
) -> bool {
    abstraction(dep_state).get_version(obj) == sequential_execution(log.take(n)).get_version(obj)
}

/// Base case: the initial `DepState` matches the empty log prefix.
pub proof fn lemma_inductive_base(dep_state: DepState, log: Seq<Transaction>)
    requires
        dep_state.head == Map::<ObjId, SeqNum>::empty(),
        dep_state.completed_tasks == Set::<TaskId>::empty(),
    ensures
        state_matches_log_prefix(dep_state, log, 0),
{
    assert(log.take(0) =~= Seq::<Transaction>::empty());
    assert(sequential_execution(log.take(0)) == ExecutionState::init());
    assert(log_task_ids(log.take(0)) =~= Set::<TaskId>::empty());
    assert forall|obj: ObjId| per_object_version_correct_at(dep_state, log, 0, obj) by {
        assert(abstraction(dep_state).get_version(obj) == sequential_execution(
            log.take(0),
        ).get_version(obj));
    }
}

/// Inductive step: if `dep_state` matches `log.take(n)`, then after
/// applying `advance_head` with `log[n].write_set` and inserting `log[n].task_id`
/// into `completed_tasks`, the result matches `log.take(n+1)`.
///
/// This is the key lemma: both the ghost `commit_effects` and
/// `sequential_step` apply `advance_head` with the same write set, so the
/// resulting head/object_versions agree per-object.
pub proof fn lemma_inductive_step(
    old_state: DepState,
    new_state: DepState,
    log: Seq<Transaction>,
    n: int,
)
    requires
        0 <= n < log.len(),
        log_well_formed(log),
        state_matches_log_prefix(old_state, log, n),
        // The commit applied advance_head with log[n]'s write set
        new_state.head == advance_head(old_state.head, log[n].write_set),
        new_state.completed_tasks == old_state.completed_tasks.insert(log[n].task_id),
        // u64::MAX guard for existing written objects
        forall|obj: ObjId|
            log[n].write_set.contains(obj) && old_state.head.contains_key(obj)
                ==> old_state.head[obj].value < u64::MAX,
    ensures
        state_matches_log_prefix(new_state, log, n + 1),
{
    // Show sequential_execution(log.take(n+1)) == sequential_step(sequential_execution(log.take(n)), log[n])
    lemma_sequential_execution_take_step(log, n);

    let old_seq = sequential_execution(log.take(n));
    let new_seq = sequential_execution(log.take(n + 1));
    let txn = log[n];

    assert(new_seq == sequential_step(old_seq, txn));

    // Per-object: both sides apply advance_head to the same base with the same writes
    assert forall|obj: ObjId| #[trigger]
        per_object_version_correct_at(new_state, log, n + 1, obj) by {
        // abstraction(old_state).get_version(obj) == old_seq.get_version(obj)
        // by the inductive hypothesis
        assert(per_object_version_correct_at(old_state, log, n, obj));

        // Both new_state.head and new_seq.object_versions are advance_head applied
        // to the same base map with the same write set.
        // abstraction(old_state).object_versions == old_state.head
        // old_seq.object_versions == sequential_execution(log.take(n)).object_versions
        // These agree per get_version by hypothesis.

        // new_state head uses advance_head(old_state.head, txn.write_set)
        // new_seq uses advance_head(old_seq.object_versions, txn.write_set)

        // For written objects:
        //   new head_version = head_version(old_state.head, obj).next_spec()
        //   new seq version = old_seq.get_version(obj).next_spec()
        //   These are equal because head_version(old_state.head, obj) == abstraction(old_state).get_version(obj)
        //   == old_seq.get_version(obj)

        // For non-written objects:
        //   new head_version = old head_version (unchanged)
        //   new seq version = old seq version (unchanged)
        //   Equal by inductive hypothesis.

        lemma_sequential_step_get_version(old_seq, txn, obj);

        if txn.write_set.contains(obj) {
            // new_state: advance_head puts head_version(old_state.head, obj).next_spec()
            assert(new_state.head.contains_key(obj));
            assert(new_state.head[obj] == head_version(old_state.head, obj).next_spec());
            // abstraction(new_state).get_version(obj) == new_state.head[obj]
            //   since new_state.head.contains_key(obj)
            assert(abstraction(new_state).get_version(obj) == new_state.head[obj]);

            // head_version(old_state.head, obj) == abstraction(old_state).get_version(obj)
            assert(head_version(old_state.head, obj) == abstraction(old_state).get_version(obj));
            // == old_seq.get_version(obj) by hypothesis
            assert(abstraction(old_state).get_version(obj) == old_seq.get_version(obj));

            // So new_state version == old_seq.get_version(obj).next_spec() == new_seq version
            assert(new_seq.get_version(obj) == old_seq.get_version(obj).next_spec());
        } else {
            // Non-written: preserved from old state
            if old_state.head.contains_key(obj) {
                assert(new_state.head.contains_key(obj));
                assert(new_state.head[obj] == old_state.head[obj]);
                assert(abstraction(new_state).get_version(obj) == abstraction(
                    old_state,
                ).get_version(obj));
            } else {
                // obj not in old_state.head and not written → not in new_state.head
                assert(!new_state.head.contains_key(obj));
                assert(abstraction(new_state).get_version(obj).value == INITIAL_VERSION);
                assert(abstraction(old_state).get_version(obj).value == INITIAL_VERSION);
            }
            assert(new_seq.get_version(obj) == old_seq.get_version(obj));
        }
    }

    // completed_tasks correspondence
    lemma_sequential_execution_executed_tasks(log.take(n));
    lemma_sequential_execution_executed_tasks(log.take(n + 1));

    // Show log_task_ids(log.take(n+1)) == log_task_ids(log.take(n)).insert(log[n].task_id)
    assert(log.take(n + 1) =~= log.take(n).push(log[n]));
    assert(log_task_ids(log.take(n + 1)) =~= log_task_ids(log.take(n)).insert(log[n].task_id)) by {
        assert forall|tid: TaskId| log_task_ids(log.take(n + 1)).contains(tid) implies log_task_ids(
            log.take(n),
        ).contains(tid) || tid == log[n].task_id by {
            let prefix = log.take(n + 1);
            let i = choose|i: int| 0 <= i < prefix.len() && prefix[i].task_id == tid;
            if i < n {
                assert(log.take(n)[i] == prefix[i]);
            }
        }
        assert forall|tid: TaskId|
            log_task_ids(log.take(n)).contains(tid) || tid == log[n].task_id implies log_task_ids(
            log.take(n + 1),
        ).contains(tid) by {
            let prefix_n = log.take(n);
            let prefix_n1 = log.take(n + 1);
            if log_task_ids(prefix_n).contains(tid) {
                let i = choose|i: int| 0 <= i < prefix_n.len() && prefix_n[i].task_id == tid;
                assert(prefix_n1[i] == prefix_n[i]);
            } else {
                assert(prefix_n1[n] == log[n]);
            }
        }
    }
}

/// General inductive theorem: for any well-formed log, if a `DepState` is
/// produced by sequentially applying `advance_head` for each transaction
/// (as `commit_effects` does), then `per_object_version_correct` holds
/// for every object.
///
/// This discharges the `per_object_version_correct` precondition of
/// `theorem_deterministic_execution` for arbitrary N-task executions,
/// closing the gap between example harnesses and the general case.
pub proof fn lemma_inductive_n_tasks(dep_state: DepState, log: Seq<Transaction>)
    requires
        log_well_formed(log),
        state_matches_log_prefix(dep_state, log, log.len() as int),
    ensures
        forall|obj: ObjId| per_object_version_correct(dep_state, log, obj),
{
    assert(log.take(log.len() as int) =~= log);
    assert forall|obj: ObjId| per_object_version_correct(dep_state, log, obj) by {
        assert(per_object_version_correct_at(dep_state, log, log.len() as int, obj));
        assert(abstraction(dep_state).get_version(obj) == sequential_execution(
            log.take(log.len() as int),
        ).get_version(obj));
        assert(sequential_execution(log.take(log.len() as int)) == sequential_execution(log));
    }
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
