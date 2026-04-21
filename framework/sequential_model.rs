// Copyright (c) Mysten Labs, Inc.
// SPDX-License-Identifier: Apache-2.0
//! Sequential Reference Model for Refinement Proof
//!
//! Defines the specification of sequential execution that concurrent
//! deterministic execution must refine to.
//!
//! Uses the same `advance_head` operation as the ghost state boundary,
//! making the abstraction a direct projection.
use super::boundary::{advance_head, head_version, lemma_advance_head_commutes};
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
            #![auto]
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
            #![auto]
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
            #![auto]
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
            #![auto]
            txn.write_set.contains(o) && state.object_versions.contains_key(o)
                ==> state.object_versions[o].value < MAX_VERSION,
    ensures
        sequential_step(state, txn).well_formed(),
{
    let new_versions = advance_head(state.object_versions, txn.write_set);
    assert forall|obj: ObjId|
        #![auto]
        new_versions.contains_key(obj) implies new_versions[obj].value > INITIAL_VERSION by {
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

// =============================================================================
// LOG PROPERTIES
// =============================================================================
/// Set of task IDs appearing in a log.
pub open spec fn log_task_ids(log: Seq<Transaction>) -> Set<TaskId> {
    Set::new(|tid: TaskId| exists|i: int| 0 <= i < log.len() && #[trigger] log[i].task_id == tid)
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
            assert forall|tid: TaskId|
                #![auto]
                log_task_ids(log).contains(tid) implies log_task_ids(prefix).contains(tid) || tid
                == last.task_id by {
                let i = choose|i: int| 0 <= i < log.len() && #[trigger] log[i].task_id == tid;
                if i < prefix.len() {
                    vstd::seq_lib::lemma_seq_take_index(log, n, i);
                    assert(prefix[i] == log[i]);
                }
            }
            assert forall|tid: TaskId|
                #![auto]
                log_task_ids(prefix).contains(tid) || tid == last.task_id implies log_task_ids(
                log,
            ).contains(tid) by {
                if log_task_ids(prefix).contains(tid) {
                    let i = choose|i: int|
                        0 <= i < prefix.len() && #[trigger] prefix[i].task_id == tid;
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

// =============================================================================
// COMMUTATIVITY
// =============================================================================
/// Two transactions are independent: their write sets are disjoint.
///
/// Independent transactions commute (see `lemma_transactions_commute`): they
/// can execute in either order and reach the same state, which is the
/// foundation for schedule-independence of the concurrent runtime.
pub open spec fn transactions_independent(t1: Transaction, t2: Transaction) -> bool {
    t1.write_set.disjoint(t2.write_set)
}

/// Two independent transactions commute in sequential execution.
///
/// Connects `lemma_advance_head_commutes` (boundary.rs) to the sequential
/// reference model: if two transactions touch disjoint object sets, executing
/// them in either order produces the same `ExecutionState`.
///
/// This is the core step used by `lemma_adjacent_swap_preserves_execution`
/// (refinement.rs) to prove that any permutation of independent tasks yields
/// the same `sequential_execution` result as the canonical log order.
pub proof fn lemma_transactions_commute(state: ExecutionState, t1: Transaction, t2: Transaction)
    requires
        transactions_independent(t1, t2),
        forall|obj: ObjId|
            #![auto]
            t1.write_set.contains(obj) && state.object_versions.contains_key(obj)
                ==> state.object_versions[obj].value < MAX_VERSION,
        forall|obj: ObjId|
            #![auto]
            t2.write_set.contains(obj) && state.object_versions.contains_key(obj)
                ==> state.object_versions[obj].value < MAX_VERSION,
    ensures
        sequential_step(sequential_step(state, t1), t2) == sequential_step(
            sequential_step(state, t2),
            t1,
        ),
{
    // object_versions: advance_head commutes for disjoint write sets
    lemma_advance_head_commutes(state.object_versions, t1.write_set, t2.write_set);
    let s12 = sequential_step(sequential_step(state, t1), t2);
    let s21 = sequential_step(sequential_step(state, t2), t1);
    assert(s12.object_versions == s21.object_versions);
    // executed_tasks: Set::insert is order-independent
    assert(s12.executed_tasks =~= s21.executed_tasks);
}

/// All transactions in log have unique task IDs.
pub open spec fn log_has_unique_task_ids(log: Seq<Transaction>) -> bool {
    forall|i: int, j: int| #![auto] (0 <= i < j < log.len()) ==> log[i].task_id != log[j].task_id
}

/// Log is well-formed (unique task IDs).
pub open spec fn log_well_formed(log: Seq<Transaction>) -> bool {
    log_has_unique_task_ids(log)
}

} // verus!
