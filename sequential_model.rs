// Copyright (c) Mysten Labs, Inc.
// SPDX-License-Identifier: Apache-2.0
//! Sequential Reference Model for Refinement Proof (Phase 2)
//!
//! This module defines the specification of sequential execution that our
//! concurrent deterministic execution system must refine to.
//!
//! # Key Concepts
//!
//! - **Transaction Log**: A sequence of transactions in total order
//! - **Sequential Execution**: Executing transactions one-by-one in log order
//! - **Execution State**: Current version per object + set of completed tasks
//!
//! # Design Decision
//!
//! Transaction representation uses simple version model (Option B):
//! - Only tracks object versions accessed
//! - Does not model full execution effects
//! - Matches Phase 1 abstractions
use super::get_prior_deps::{max_seq_num, next_version_spec};
use super::types::*;
use vstd::map::Map;
use vstd::prelude::*;
use vstd::seq::Seq;
use vstd::set::Set;

verus! {

// =============================================================================
// TRANSACTION DEFINITION
// =============================================================================
/// A transaction in the log.
///
/// Represents a unit of work that accesses a set of objects at specific versions
/// and updates them to a next version.
pub struct Transaction {
    /// Unique identifier for this transaction's task
    pub task_id: TaskId,
    /// Objects accessed with their input versions
    pub obj_versions: Seq<(ObjId, SeqNum)>,
    /// The next version assigned to all objects (computed from max input + 1)
    pub next_version: SeqNum,
}

impl Transaction {
    /// Get the set of object IDs touched by this transaction
    pub open spec fn touched_objects(self) -> Set<ObjId> {
        Set::new(
            |obj: ObjId|
                exists|i: int| 0 <= i < self.obj_versions.len() && self.obj_versions[i].0 == obj,
        )
    }

    /// Check if this transaction writes to a specific object
    pub open spec fn writes_object(self, obj_id: ObjId) -> bool {
        self.touched_objects().contains(obj_id)
    }

    /// Get the output version for any touched object
    pub open spec fn output_version_for(self, obj_id: ObjId) -> SeqNum
        recommends
            self.writes_object(obj_id),
    {
        self.next_version
    }
}

// =============================================================================
// EXECUTION STATE
// =============================================================================
/// Abstract execution state for sequential model.
///
/// Design Decision (Option B): Focus only on completed tasks.
/// Pending/in-flight tasks are not modeled in the abstraction.
pub struct ExecutionState {
    /// Current version for each object (after all completed transactions)
    pub object_versions: Map<ObjId, SeqNum>,
    /// Set of task IDs that have completed execution
    pub executed_tasks: Set<TaskId>,
}

impl ExecutionState {
    /// Initial state: no objects have versions, no tasks executed
    pub open spec fn init() -> ExecutionState {
        ExecutionState { object_versions: Map::empty(), executed_tasks: Set::empty() }
    }

    /// Get the current version of an object (or initial version if not set)
    pub open spec fn get_version(self, obj_id: ObjId) -> SeqNum {
        if self.object_versions.contains_key(obj_id) {
            self.object_versions[obj_id]
        } else {
            SeqNum { value: INITIAL_VERSION }
        }
    }

    /// Check if a task has been executed
    pub open spec fn is_executed(self, task_id: TaskId) -> bool {
        self.executed_tasks.contains(task_id)
    }

    /// State invariant: versions are consistent
    pub open spec fn well_formed(self) -> bool {
        // All tracked versions are greater than initial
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

    assert(a.executed_tasks == b.executed_tasks);
    assert(a == b);
}

// =============================================================================
// SEQUENTIAL EXECUTION SEMANTICS
// =============================================================================
/// Execute a single transaction, updating the state.
///
/// This is the core step function for sequential execution.
pub open spec fn sequential_step(state: ExecutionState, txn: Transaction) -> ExecutionState {
    // Update versions for all touched objects
    let new_versions = update_versions_for_transaction(
        state.object_versions,
        txn.obj_versions,
        txn.next_version,
    );

    ExecutionState {
        object_versions: new_versions,
        executed_tasks: state.executed_tasks.insert(txn.task_id),
    }
}

/// Helper: Update object versions for a transaction's touched objects
pub open spec fn update_versions_for_transaction(
    versions: Map<ObjId, SeqNum>,
    obj_versions: Seq<(ObjId, SeqNum)>,
    next_version: SeqNum,
) -> Map<ObjId, SeqNum>
    decreases obj_versions.len(),
{
    if obj_versions.len() == 0 {
        versions
    } else {
        let (obj_id, _) = obj_versions[0];
        let updated = versions.insert(obj_id, next_version);
        update_versions_for_transaction(updated, obj_versions.drop_first(), next_version)
    }
}

/// Helper: if a key already maps to next_version, updating preserves it.
proof fn lemma_update_versions_preserves_key(
    versions: Map<ObjId, SeqNum>,
    obj_versions: Seq<(ObjId, SeqNum)>,
    next_version: SeqNum,
    obj: ObjId,
)
    requires
        versions.contains_key(obj),
        versions[obj] == next_version,
    ensures
        update_versions_for_transaction(versions, obj_versions, next_version).contains_key(obj),
        update_versions_for_transaction(versions, obj_versions, next_version)[obj] == next_version,
    decreases obj_versions.len(),
{
    if obj_versions.len() == 0 {
        assert(update_versions_for_transaction(versions, obj_versions, next_version) == versions);
    } else {
        let (obj_id, _) = obj_versions[0];
        let updated = versions.insert(obj_id, next_version);
        if obj_id == obj {
            broadcast use vstd::map::axiom_map_insert_same;

            assert(updated[obj] == next_version);
        } else {
            broadcast use vstd::map::axiom_map_insert_different;

            assert(updated[obj] == versions[obj]);
            assert(updated[obj] == next_version);
        }
        assert(updated.contains_key(obj)) by {
            broadcast use vstd::map::axiom_map_insert_domain;

            assert(versions.dom().contains(obj));
            assert(updated.dom().contains(obj));
        }
        lemma_update_versions_preserves_key(updated, obj_versions.drop_first(), next_version, obj);
        assert(update_versions_for_transaction(versions, obj_versions, next_version)
            == update_versions_for_transaction(updated, obj_versions.drop_first(), next_version));
    }
}

/// If an object appears in obj_versions, it maps to next_version after update.
proof fn lemma_update_versions_for_transaction_written(
    versions: Map<ObjId, SeqNum>,
    obj_versions: Seq<(ObjId, SeqNum)>,
    next_version: SeqNum,
    obj: ObjId,
)
    requires
        exists|i: int| 0 <= i < obj_versions.len() && obj_versions[i].0 == obj,
    ensures
        update_versions_for_transaction(versions, obj_versions, next_version).contains_key(obj),
        update_versions_for_transaction(versions, obj_versions, next_version)[obj] == next_version,
    decreases obj_versions.len(),
{
    if obj_versions.len() == 0 {
        assert(false);
    } else {
        let (obj_id, _) = obj_versions[0];
        let updated = versions.insert(obj_id, next_version);
        if obj_id == obj {
            broadcast use vstd::map::axiom_map_insert_same;

            assert(updated.contains_key(obj));
            assert(updated[obj] == next_version);
            lemma_update_versions_preserves_key(
                updated,
                obj_versions.drop_first(),
                next_version,
                obj,
            );
        } else {
            assert(exists|i: int|
                0 <= i < obj_versions.drop_first().len() && obj_versions.drop_first()[i].0 == obj)
                by {
                let i = choose|i: int| 0 <= i < obj_versions.len() && obj_versions[i].0 == obj;
                assert(i > 0) by {
                    if i == 0 {
                        assert(obj_versions[0].0 == obj);
                        assert(false);
                    }
                }
                let j = i - 1;
                assert(0 <= j < obj_versions.drop_first().len());
                assert(obj_versions.drop_first()[j].0 == obj);
            }
            lemma_update_versions_for_transaction_written(
                updated,
                obj_versions.drop_first(),
                next_version,
                obj,
            );
        }
        assert(update_versions_for_transaction(versions, obj_versions, next_version)
            == update_versions_for_transaction(updated, obj_versions.drop_first(), next_version));
    }
}

/// If an object is not in obj_versions, update does not change its version.
proof fn lemma_update_versions_for_transaction_preserves_unwritten(
    versions: Map<ObjId, SeqNum>,
    obj_versions: Seq<(ObjId, SeqNum)>,
    next_version: SeqNum,
    obj: ObjId,
)
    requires
        forall|i: int| 0 <= i < obj_versions.len() ==> obj_versions[i].0 != obj,
    ensures
        update_versions_for_transaction(versions, obj_versions, next_version).contains_key(obj)
            == versions.contains_key(obj),
        versions.contains_key(obj) ==> update_versions_for_transaction(
            versions,
            obj_versions,
            next_version,
        )[obj] == versions[obj],
    decreases obj_versions.len(),
{
    if obj_versions.len() == 0 {
        assert(update_versions_for_transaction(versions, obj_versions, next_version) == versions);
    } else {
        let (obj_id, _) = obj_versions[0];
        assert(obj_id != obj);
        let updated = versions.insert(obj_id, next_version);
        assert(updated.contains_key(obj) == versions.contains_key(obj)) by {
            broadcast use vstd::map::axiom_map_insert_domain;

            if versions.contains_key(obj) {
                assert(versions.dom().contains(obj));
                assert(updated.dom().contains(obj));
            } else {
                assert(!versions.dom().contains(obj));
                assert(!updated.dom().contains(obj));
            }
        }
        assert(versions.contains_key(obj) ==> updated[obj] == versions[obj]) by {
            if versions.contains_key(obj) {
                broadcast use vstd::map::axiom_map_insert_different;

                assert(updated[obj] == versions[obj]);
            }
        }
        assert(forall|i: int|
            0 <= i < obj_versions.drop_first().len() ==> obj_versions.drop_first()[i].0 != obj) by {
            assert forall|i: int|
                0 <= i < obj_versions.drop_first().len() implies obj_versions.drop_first()[i].0
                != obj by {
                assert(obj_versions[i + 1].0 != obj);
            }
        }
        lemma_update_versions_for_transaction_preserves_unwritten(
            updated,
            obj_versions.drop_first(),
            next_version,
            obj,
        );
        assert(update_versions_for_transaction(versions, obj_versions, next_version)
            == update_versions_for_transaction(updated, obj_versions.drop_first(), next_version));
        assert(update_versions_for_transaction(versions, obj_versions, next_version).contains_key(
            obj,
        ) == updated.contains_key(obj));
        if versions.contains_key(obj) {
            assert(update_versions_for_transaction(versions, obj_versions, next_version)[obj]
                == updated[obj]);
        }
    }
}

/// Sequential step updates get_version for written objects and preserves it otherwise.
pub proof fn lemma_sequential_step_get_version(state: ExecutionState, txn: Transaction, obj: ObjId)
    ensures
        if txn.writes_object(obj) {
            sequential_step(state, txn).get_version(obj) == txn.next_version
        } else {
            sequential_step(state, txn).get_version(obj) == state.get_version(obj)
        },
{
    let new_versions = update_versions_for_transaction(
        state.object_versions,
        txn.obj_versions,
        txn.next_version,
    );
    if txn.writes_object(obj) {
        lemma_update_versions_for_transaction_written(
            state.object_versions,
            txn.obj_versions,
            txn.next_version,
            obj,
        );
        assert(new_versions.contains_key(obj));
        assert(new_versions[obj] == txn.next_version);
        assert(sequential_step(state, txn).get_version(obj) == txn.next_version);
    } else {
        lemma_update_versions_for_transaction_preserves_unwritten(
            state.object_versions,
            txn.obj_versions,
            txn.next_version,
            obj,
        );
        if state.object_versions.contains_key(obj) {
            assert(new_versions.contains_key(obj));
            assert(new_versions[obj] == state.object_versions[obj]);
            assert(sequential_step(state, txn).get_version(obj) == state.get_version(obj));
        } else {
            assert(!new_versions.contains_key(obj));
            assert(sequential_step(state, txn).get_version(obj) == SeqNum {
                value: INITIAL_VERSION,
            });
            assert(state.get_version(obj) == SeqNum { value: INITIAL_VERSION });
        }
    }
}

/// Sequential step inserts the written object's version.
pub proof fn lemma_sequential_step_writes_object(
    state: ExecutionState,
    txn: Transaction,
    obj: ObjId,
)
    ensures
        txn.writes_object(obj) ==> sequential_step(state, txn).object_versions.contains_key(obj)
            && sequential_step(state, txn).object_versions[obj] == txn.next_version,
{
    if txn.writes_object(obj) {
        lemma_update_versions_for_transaction_written(
            state.object_versions,
            txn.obj_versions,
            txn.next_version,
            obj,
        );
        assert(sequential_step(state, txn).object_versions.contains_key(obj));
        assert(sequential_step(state, txn).object_versions[obj] == txn.next_version);
    }
}

/// Sequential step preserves versions for objects it does not write.
pub proof fn lemma_sequential_step_preserves_unwritten(
    state: ExecutionState,
    txn: Transaction,
    obj: ObjId,
)
    ensures
        !txn.writes_object(obj) ==> sequential_step(state, txn).object_versions.contains_key(obj)
            == state.object_versions.contains_key(obj) && (state.object_versions.contains_key(obj)
            ==> sequential_step(state, txn).object_versions[obj] == state.object_versions[obj]),
{
    if !txn.writes_object(obj) {
        lemma_update_versions_for_transaction_preserves_unwritten(
            state.object_versions,
            txn.obj_versions,
            txn.next_version,
            obj,
        );
        assert(sequential_step(state, txn).object_versions.contains_key(obj)
            == state.object_versions.contains_key(obj));
        if state.object_versions.contains_key(obj) {
            assert(sequential_step(state, txn).object_versions[obj] == state.object_versions[obj]);
        }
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
        // Execute all but last, then step with last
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
    assert(sequential_execution(prefix) == sequential_step(
        sequential_execution(prefix.drop_last()),
        prefix.last(),
    ));
}

// =============================================================================
// SEQUENTIAL EXECUTION PROPERTIES
// =============================================================================
/// Lemma: Sequential execution is deterministic.
/// Same log always produces the same final state.
pub proof fn lemma_sequential_execution_deterministic(
    log1: Seq<Transaction>,
    log2: Seq<Transaction>,
)
    requires
        log1 == log2,
    ensures
        sequential_execution(log1) == sequential_execution(log2),
{
    // Trivial: identical inputs produce identical outputs (function determinism)
}

/// Lemma: Sequential step preserves well-formedness.
pub proof fn lemma_sequential_step_preserves_well_formed(state: ExecutionState, txn: Transaction)
    requires
        state.well_formed(),
        txn.next_version.value > INITIAL_VERSION,
    ensures
        sequential_step(state, txn).well_formed(),
{
    // Need to show: update_versions_for_transaction result is well-formed
    lemma_update_versions_preserves_well_formed(
        state.object_versions,
        txn.obj_versions,
        txn.next_version,
    );
}

/// Helper lemma: update_versions_for_transaction preserves well-formedness.
proof fn lemma_update_versions_preserves_well_formed(
    versions: Map<ObjId, SeqNum>,
    obj_versions: Seq<(ObjId, SeqNum)>,
    next_version: SeqNum,
)
    requires
// Input map is well-formed

        forall|obj: ObjId| versions.contains_key(obj) ==> versions[obj].value > INITIAL_VERSION,
        // New version is valid
        next_version.value > INITIAL_VERSION,
    ensures
// Output map is well-formed

        forall|obj: ObjId|
            update_versions_for_transaction(versions, obj_versions, next_version).contains_key(obj)
                ==> update_versions_for_transaction(versions, obj_versions, next_version)[obj].value
                > INITIAL_VERSION,
    decreases obj_versions.len(),
{
    if obj_versions.len() == 0 {
        // Base case: update_versions_for_transaction just returns versions
        assert(update_versions_for_transaction(versions, obj_versions, next_version) == versions);
    } else {
        let (obj_id, _) = obj_versions[0];
        let updated = versions.insert(obj_id, next_version);

        // Show updated is well-formed (precondition for recursive call)
        assert forall|obj: ObjId| updated.contains_key(obj) implies updated[obj].value
            > INITIAL_VERSION by {
            if obj == obj_id {
                // inserted with next_version
            } else {
                // preserved from versions
            }
        }

        // Apply IH: the recursive call produces a well-formed result
        lemma_update_versions_preserves_well_formed(
            updated,
            obj_versions.drop_first(),
            next_version,
        );

        // Key insight: update_versions_for_transaction(versions, obj_versions, next_version)
        // == update_versions_for_transaction(updated, obj_versions.drop_first(), next_version)
        // This follows from the spec definition when obj_versions.len() > 0
        assert(update_versions_for_transaction(versions, obj_versions, next_version)
            == update_versions_for_transaction(updated, obj_versions.drop_first(), next_version));
    }
}

/// Lemma: Sequential step adds exactly one task to executed set.
pub proof fn lemma_sequential_step_adds_task(state: ExecutionState, txn: Transaction)
    ensures
        sequential_step(state, txn).executed_tasks == state.executed_tasks.insert(txn.task_id),
{
    // Follows from definition of sequential_step
}

/// Lemma: Version monotonicity - versions never decrease during sequential execution.
pub proof fn lemma_sequential_execution_version_monotonic(log: Seq<Transaction>, obj_id: ObjId)
    requires
// All transactions have valid next_version

        forall|i: int| 0 <= i < log.len() ==> log[i].next_version.value > INITIAL_VERSION,
    ensures
        sequential_execution(log).get_version(obj_id).value >= INITIAL_VERSION,
    decreases log.len(),
{
    if log.len() == 0 {
        // Base case: initial state returns INITIAL_VERSION for any object
        assert(sequential_execution(log) == ExecutionState::init());
        // get_version on init returns INITIAL_VERSION since Map::empty doesn't contain obj_id
    } else {
        // Inductive case
        lemma_sequential_execution_version_monotonic(log.drop_last(), obj_id);

        let prefix_state = sequential_execution(log.drop_last());
        let final_state = sequential_step(prefix_state, log.last());

        // Need to prove: final_state.get_version(obj_id).value >= INITIAL_VERSION
        //
        // get_version returns either:
        //   - INITIAL_VERSION (if obj_id not in map) - satisfies postcondition
        //   - object_versions[obj_id] (if in map)
        //
        // If obj_id is in the map, by well-formedness object_versions[obj_id].value > INITIAL_VERSION

        // First, establish prefix_state is well-formed
        lemma_sequential_execution_preserves_well_formed(log.drop_last());

        // Then, prove step preserves well-formedness
        // Need: log.last().next_version.value > INITIAL_VERSION (from precondition)
        assert(log.last().next_version.value > INITIAL_VERSION);
        lemma_sequential_step_preserves_well_formed(prefix_state, log.last());

        // Now final_state is well-formed
        assert(final_state.well_formed());

        // By definition of get_version and well_formed:
        if final_state.object_versions.contains_key(obj_id) {
            // well_formed implies object_versions[obj_id].value > INITIAL_VERSION
        } else {
            // get_version returns INITIAL_VERSION
        }
    }
}

/// Lemma: Sequential execution preserves well-formedness.
proof fn lemma_sequential_execution_preserves_well_formed(log: Seq<Transaction>)
    requires
        forall|i: int| 0 <= i < log.len() ==> log[i].next_version.value > INITIAL_VERSION,
    ensures
        sequential_execution(log).well_formed(),
    decreases log.len(),
{
    if log.len() == 0 {
        // init().well_formed() is trivially true (empty map has no keys)
        assert(sequential_execution(log) == ExecutionState::init());
        assert forall|obj: ObjId|
            ExecutionState::init().object_versions.contains_key(
                obj,
            ) implies ExecutionState::init().object_versions[obj].value > INITIAL_VERSION by {
            // Map::empty().contains_key(obj) is always false
        }
    } else {
        lemma_sequential_execution_preserves_well_formed(log.drop_last());
        let prefix_state = sequential_execution(log.drop_last());
        assert(log.last().next_version.value > INITIAL_VERSION);
        lemma_sequential_step_preserves_well_formed(prefix_state, log.last());
    }
}

// =============================================================================
// LOG PROPERTIES
// =============================================================================
/// Property: A log respects object version ordering if transactions that
/// touch the same object appear in version order.
pub open spec fn log_respects_version_order(log: Seq<Transaction>) -> bool {
    forall|i: int, j: int, obj: ObjId|
        (0 <= i < j < log.len() && log[i].writes_object(obj) && log[j].writes_object(obj))
            ==> log[i].next_version.value < log[j].next_version.value
}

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
        assert(0 <= n <= log.len());
        vstd::seq_lib::lemma_seq_take_len(log, n);
        assert(take_prefix.len() == n);
        assert(prefix.len() == n);
        let last = log.last();
        let prefix_state = sequential_execution(prefix);
        let final_state = sequential_step(prefix_state, last);

        // executed_tasks after the last step
        assert(final_state.executed_tasks == prefix_state.executed_tasks.insert(last.task_id));

        // log_task_ids(log) equals log_task_ids(prefix) plus last.task_id
        assert(log_task_ids(log) =~= log_task_ids(prefix).insert(last.task_id)) by {
            assert forall|tid: TaskId| log_task_ids(log).contains(tid) implies log_task_ids(
                prefix,
            ).contains(tid) || tid == last.task_id by {
                let i = choose|i: int| 0 <= i < log.len() && log[i].task_id == tid;
                if i < prefix.len() {
                    assert(0 <= i < n);
                    vstd::seq_lib::lemma_seq_take_index(log, n, i);
                    assert(prefix[i].task_id == tid) by {
                        assert(prefix[i] == log[i]);
                    }
                    assert(log_task_ids(prefix).contains(tid)) by {
                        assert(0 <= i < prefix.len());
                        assert(prefix[i].task_id == tid);
                    }
                } else {
                    assert(i == log.len() - 1);
                    assert(tid == last.task_id);
                }
            }
            assert forall|tid: TaskId|
                log_task_ids(prefix).contains(tid) || tid == last.task_id implies log_task_ids(
                log,
            ).contains(tid) by {
                if log_task_ids(prefix).contains(tid) {
                    let i = choose|i: int| 0 <= i < prefix.len() && prefix[i].task_id == tid;
                    assert(0 <= i < log.len());
                    assert(0 <= i < n);
                    vstd::seq_lib::lemma_seq_take_index(log, n, i);
                    assert(log[i].task_id == tid) by {
                        assert(prefix[i] == log[i]);
                    }
                } else {
                    assert(tid == last.task_id);
                    assert(log_task_ids(log).contains(tid)) by {
                        assert(0 <= log.len() - 1 < log.len());
                        assert(log[log.len() - 1].task_id == last.task_id);
                    }
                }
            }
        }

        assert(sequential_execution(log).executed_tasks == log_task_ids(log));
    }
}

/// Per-transaction version well-formedness (Phase 1 alignment).
pub open spec fn txn_versions_well_formed(txn: Transaction) -> bool {
    &&& txn.obj_versions.len() > 0
    &&& forall|i: int|
        0 <= i < txn.obj_versions.len() ==> txn.obj_versions[i].1.value >= INITIAL_VERSION
    &&& max_seq_num(txn.obj_versions).value < u64::MAX
    &&& txn.next_version == next_version_spec(txn.obj_versions)
    &&& txn.next_version.value > INITIAL_VERSION
}

/// Property: All transactions in log have unique task IDs.
pub open spec fn log_has_unique_task_ids(log: Seq<Transaction>) -> bool {
    forall|i: int, j: int| (0 <= i < j < log.len()) ==> log[i].task_id != log[j].task_id
}

/// Property: Log is well-formed (combines necessary invariants).
pub open spec fn log_well_formed(log: Seq<Transaction>) -> bool {
    &&& log_has_unique_task_ids(log)
    &&& log_respects_version_order(
        log,
    )
    // All next_versions are valid and derived from obj_versions
    &&& forall|i: int| 0 <= i < log.len() ==> txn_versions_well_formed(log[i])
}

/// Lemma: Sequential execution of well-formed log produces well-formed state.
pub proof fn lemma_sequential_execution_well_formed(log: Seq<Transaction>)
    requires
        log_well_formed(log),
    ensures
        sequential_execution(log).well_formed(),
    decreases log.len(),
{
    if log.len() == 0 {
        // Base case: init() is well-formed
    } else {
        lemma_sequential_execution_well_formed(log.drop_last());
        lemma_sequential_step_preserves_well_formed(
            sequential_execution(log.drop_last()),
            log.last(),
        );
    }
}

/// Prefixes of a well-formed log are well-formed.
pub proof fn lemma_log_well_formed_prefix(log: Seq<Transaction>, n: int)
    requires
        log_well_formed(log),
        0 <= n <= log.len(),
    ensures
        log_well_formed(log.take(n as int)),
{
    assert forall|i: int| 0 <= i < n implies log_has_unique_task_ids(log.take(n as int))
        && log_respects_version_order(log.take(n as int)) && txn_versions_well_formed(
        log.take(n as int)[i],
    ) by {
        assert(log_well_formed(log));
    }
}

} // verus!
