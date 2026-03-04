// Copyright (c) Mysten Labs, Inc.
// SPDX-License-Identifier: Apache-2.0
//! Sequential Reference Model for Refinement Proof
//!
//! Defines the specification of sequential execution that concurrent
//! deterministic execution must refine to.
//!
//! Uses the same `advance_head` operation as the ghost state boundary,
//! making the abstraction a direct projection.
use super::boundary::{advance_head, head_version};
use super::types::*;
use vstd::map::Map;
use vstd::prelude::*;
use vstd::seq::Seq;
use vstd::set::Set;

verus! {

// =============================================================================
// TRANSACTION DEFINITION
// =============================================================================
/// A transaction in the reference log.
///
/// Simplified to use a write set (no input versions — ghost versioning
/// is abstract and per-object).
pub struct Transaction {
    pub task_id: TaskId,
    pub write_set: Set<ObjId>,
}

// =============================================================================
// EXECUTION STATE
// =============================================================================
/// Abstract execution state for the sequential model.
pub struct ExecutionState {
    pub object_versions: Map<ObjId, SeqNum>,
    pub executed_tasks: Set<TaskId>,
}

impl ExecutionState {
    /// Initial state: no objects have versions, no tasks executed.
    pub open spec fn init() -> ExecutionState {
        ExecutionState { object_versions: Map::empty(), executed_tasks: Set::empty() }
    }

    /// Get the current version of an object.
    pub open spec fn get_version(self, obj_id: ObjId) -> SeqNum {
        if self.object_versions.contains_key(obj_id) {
            self.object_versions[obj_id]
        } else {
            SeqNum { value: INITIAL_VERSION }
        }
    }

    /// Check if a task has been executed.
    pub open spec fn is_executed(self, task_id: TaskId) -> bool {
        self.executed_tasks.contains(task_id)
    }

    /// State invariant: all tracked versions are above initial.
    pub open spec fn well_formed(self) -> bool {
        forall|obj: ObjId|
            self.object_versions.contains_key(obj) ==> self.object_versions[obj].value
                > INITIAL_VERSION
    }
}

/// Extensional equality for execution states via get_version and executed_tasks.
pub proof fn lemma_execution_state_ext_eq(a: ExecutionState, b: ExecutionState)
    requires
        a.executed_tasks == b.executed_tasks,
        a.well_formed(),
        b.well_formed(),
        forall|obj: ObjId| a.get_version(obj) == b.get_version(obj),
    ensures
        a == b,
{
    assert(a.object_versions =~= b.object_versions) by {
        assert forall|obj: ObjId|
            a.object_versions.contains_key(obj) implies b.object_versions.contains_key(obj)
            && b.object_versions[obj] == a.object_versions[obj] by {
            assert(a.get_version(obj) == a.object_versions[obj]);
            assert(a.object_versions[obj].value > INITIAL_VERSION);
            assert(b.get_version(obj) == a.object_versions[obj]);
            assert(b.get_version(obj).value > INITIAL_VERSION);
            assert(b.object_versions.contains_key(obj));
            assert(b.object_versions[obj] == a.object_versions[obj]);
        }
        assert forall|obj: ObjId|
            b.object_versions.contains_key(obj) implies a.object_versions.contains_key(obj)
            && a.object_versions[obj] == b.object_versions[obj] by {
            assert(b.get_version(obj) == b.object_versions[obj]);
            assert(b.object_versions[obj].value > INITIAL_VERSION);
            assert(a.get_version(obj) == b.object_versions[obj]);
            assert(a.get_version(obj).value > INITIAL_VERSION);
            assert(a.object_versions.contains_key(obj));
            assert(a.object_versions[obj] == b.object_versions[obj]);
        }
    }
}

// =============================================================================
// SEQUENTIAL EXECUTION SEMANTICS
// =============================================================================
/// Execute a single transaction, updating the state.
///
/// Reuses `advance_head` from boundary.rs — the sequential model and the
/// ghost state use the same +1 advancement.
pub open spec fn sequential_step(state: ExecutionState, txn: Transaction) -> ExecutionState {
    ExecutionState {
        object_versions: advance_head(state.object_versions, txn.write_set),
        executed_tasks: state.executed_tasks.insert(txn.task_id),
    }
}

/// Execute all transactions in a log sequentially.
///
/// This is the reference semantics that concurrent execution must match.
pub open spec fn sequential_execution(log: Seq<Transaction>) -> ExecutionState
    decreases log.len(),
{
    if log.len() == 0 {
        ExecutionState::init()
    } else {
        let prefix_state = sequential_execution(log.drop_last());
        sequential_step(prefix_state, log.last())
    }
}

/// Unfold sequential_execution over a prefix.
pub proof fn lemma_sequential_execution_take_step(log: Seq<Transaction>, n: int)
    requires
        0 <= n < log.len(),
    ensures
        sequential_execution(log.take((n + 1) as int)) == sequential_step(
            sequential_execution(log.take(n as int)),
            log[n],
        ),
{
    let prefix = log.take((n + 1) as int);
    assert(prefix.len() == n + 1);
    assert(prefix.last() == log[n]);
    assert(prefix.drop_last() == log.take(n as int));
}

// =============================================================================
// SEQUENTIAL STEP PROPERTIES
// =============================================================================
/// Sequential step updates get_version for written objects and preserves otherwise.
pub proof fn lemma_sequential_step_get_version(state: ExecutionState, txn: Transaction, obj: ObjId)
    ensures
        if txn.write_set.contains(obj) {
            sequential_step(state, txn).get_version(obj) == state.get_version(obj).next_spec()
        } else {
            sequential_step(state, txn).get_version(obj) == state.get_version(obj)
        },
{
    let new_versions = advance_head(state.object_versions, txn.write_set);
    if txn.write_set.contains(obj) {
        // advance_head domain: writes.contains(obj) so new_versions.contains_key(obj)
        // advance_head value: head_version(state.object_versions, obj).next_spec()
        // head_version == get_version, so result == state.get_version(obj).next_spec()
        assert(new_versions.contains_key(obj));
        assert(new_versions[obj] == head_version(state.object_versions, obj).next_spec());
        assert(head_version(state.object_versions, obj) == state.get_version(obj));
    } else {
        if state.object_versions.contains_key(obj) {
            // advance_head domain: head.contains_key(obj) so preserved
            // advance_head value: head[obj] unchanged
            assert(new_versions.contains_key(obj));
            assert(new_versions[obj] == state.object_versions[obj]);
        } else {
            // obj not in domain of advance_head (no writes, no existing key)
            // get_version returns INITIAL_VERSION in both cases
            assert(!new_versions.contains_key(obj));
        }
    }
}

/// Sequential step preserves well-formedness.
pub proof fn lemma_sequential_step_preserves_well_formed(state: ExecutionState, txn: Transaction)
    requires
        state.well_formed(),
        forall|o: ObjId|
            txn.write_set.contains(o) && state.object_versions.contains_key(o)
                ==> state.object_versions[o].value < u64::MAX,
    ensures
        sequential_step(state, txn).well_formed(),
{
    let new_versions = advance_head(state.object_versions, txn.write_set);
    assert forall|obj: ObjId| new_versions.contains_key(obj) implies new_versions[obj].value
        > INITIAL_VERSION by {
        if txn.write_set.contains(obj) {
            assert(new_versions[obj] == head_version(state.object_versions, obj).next_spec());
            if state.object_versions.contains_key(obj) {
                // head_version = old value > INITIAL_VERSION (from well_formed)
                // next = old + 1 > INITIAL_VERSION
                assert(head_version(state.object_versions, obj) == state.object_versions[obj]);
                assert(state.object_versions[obj].value > INITIAL_VERSION);
            } else {
                // head_version = INITIAL_VERSION, next = INITIAL_VERSION + 1 > INITIAL_VERSION
                assert(head_version(state.object_versions, obj).value == INITIAL_VERSION);
                assert(new_versions[obj].value == INITIAL_VERSION + 1);
            }
        } else {
            // preserved from state.object_versions (obj must be in old domain, not in writes)
            assert(state.object_versions.contains_key(obj));
            assert(new_versions[obj] == state.object_versions[obj]);
        }
    }
}

/// Sequential execution preserves well-formedness (helper for inductive step).
///
/// Requires that the log prefix is already well-formed.  New objects written
/// by the last transaction default to INITIAL_VERSION and are safe to advance.
pub proof fn lemma_sequential_execution_step_well_formed(log: Seq<Transaction>)
    requires
        log.len() > 0,
        sequential_execution(log.drop_last()).well_formed(),
        forall|o: ObjId| #[trigger]
            log.last().write_set.contains(o) && sequential_execution(
                log.drop_last(),
            ).object_versions.contains_key(o) ==> sequential_execution(
                log.drop_last(),
            ).object_versions[o].value < u64::MAX,
    ensures
        sequential_execution(log).well_formed(),
{
    lemma_sequential_step_preserves_well_formed(sequential_execution(log.drop_last()), log.last());
}

// =============================================================================
// LOG PROPERTIES
// =============================================================================
/// Set of task IDs appearing in a log.
pub open spec fn log_task_ids(log: Seq<Transaction>) -> Set<TaskId> {
    Set::new(|tid: TaskId| exists|i: int| 0 <= i < log.len() && log[i].task_id == tid)
}

/// Sequential execution's executed_tasks equals the set of log task IDs.
pub proof fn lemma_sequential_execution_executed_tasks(log: Seq<Transaction>)
    ensures
        sequential_execution(log).executed_tasks == log_task_ids(log),
    decreases log.len(),
{
    if log.len() == 0 {
        assert(sequential_execution(log) == ExecutionState::init());
        assert(log_task_ids(log) =~= Set::<TaskId>::empty());
    } else {
        lemma_sequential_execution_executed_tasks(log.drop_last());
        let prefix = log.drop_last();
        let n = log.len() as int - 1;
        let take_prefix = log.take(n);
        assert(prefix == take_prefix);
        vstd::seq_lib::lemma_seq_take_len(log, n);
        let last = log.last();
        let prefix_state = sequential_execution(prefix);
        let final_state = sequential_step(prefix_state, last);

        assert(final_state.executed_tasks == prefix_state.executed_tasks.insert(last.task_id));

        assert(log_task_ids(log) =~= log_task_ids(prefix).insert(last.task_id)) by {
            assert forall|tid: TaskId| log_task_ids(log).contains(tid) implies log_task_ids(
                prefix,
            ).contains(tid) || tid == last.task_id by {
                let i = choose|i: int| 0 <= i < log.len() && log[i].task_id == tid;
                if i < prefix.len() {
                    vstd::seq_lib::lemma_seq_take_index(log, n, i);
                    assert(prefix[i] == log[i]);
                }
            }
            assert forall|tid: TaskId|
                log_task_ids(prefix).contains(tid) || tid == last.task_id implies log_task_ids(
                log,
            ).contains(tid) by {
                if log_task_ids(prefix).contains(tid) {
                    let i = choose|i: int| 0 <= i < prefix.len() && prefix[i].task_id == tid;
                    vstd::seq_lib::lemma_seq_take_index(log, n, i);
                    assert(log[i] == prefix[i]);
                    assert(0 <= i < log.len());
                } else {
                    assert(tid == last.task_id);
                    assert(0 <= log.len() - 1 < log.len());
                    assert(log[log.len() - 1].task_id == last.task_id);
                }
            }
        }
    }
}

/// All transactions in log have unique task IDs.
pub open spec fn log_has_unique_task_ids(log: Seq<Transaction>) -> bool {
    forall|i: int, j: int| (0 <= i < j < log.len()) ==> log[i].task_id != log[j].task_id
}

/// Log is well-formed (unique task IDs).
pub open spec fn log_well_formed(log: Seq<Transaction>) -> bool {
    log_has_unique_task_ids(log)
}

} // verus!
