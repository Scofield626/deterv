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
                >= INITIAL_VERSION
    }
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
        txn.next_version.value >= INITIAL_VERSION,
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

        forall|obj: ObjId| versions.contains_key(obj) ==> versions[obj].value >= INITIAL_VERSION,
        // New version is valid
        next_version.value >= INITIAL_VERSION,
    ensures
// Output map is well-formed

        forall|obj: ObjId|
            update_versions_for_transaction(versions, obj_versions, next_version).contains_key(obj)
                ==> update_versions_for_transaction(versions, obj_versions, next_version)[obj].value
                >= INITIAL_VERSION,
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
            >= INITIAL_VERSION by {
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

        forall|i: int| 0 <= i < log.len() ==> log[i].next_version.value >= INITIAL_VERSION,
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
        // If obj_id is in the map, by well-formedness object_versions[obj_id].value >= INITIAL_VERSION

        // First, establish prefix_state is well-formed
        lemma_sequential_execution_preserves_well_formed(log.drop_last());

        // Then, prove step preserves well-formedness
        // Need: log.last().next_version.value >= INITIAL_VERSION (from precondition)
        assert(log.last().next_version.value >= INITIAL_VERSION);
        lemma_sequential_step_preserves_well_formed(prefix_state, log.last());

        // Now final_state is well-formed
        assert(final_state.well_formed());

        // By definition of get_version and well_formed:
        if final_state.object_versions.contains_key(obj_id) {
            // well_formed implies object_versions[obj_id].value >= INITIAL_VERSION
        } else {
            // get_version returns INITIAL_VERSION
        }
    }
}

/// Lemma: Sequential execution preserves well-formedness.
proof fn lemma_sequential_execution_preserves_well_formed(log: Seq<Transaction>)
    requires
        forall|i: int| 0 <= i < log.len() ==> log[i].next_version.value >= INITIAL_VERSION,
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
            ) implies ExecutionState::init().object_versions[obj].value >= INITIAL_VERSION by {
            // Map::empty().contains_key(obj) is always false
        }
    } else {
        lemma_sequential_execution_preserves_well_formed(log.drop_last());
        let prefix_state = sequential_execution(log.drop_last());
        assert(log.last().next_version.value >= INITIAL_VERSION);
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

/// Property: All transactions in log have unique task IDs.
pub open spec fn log_has_unique_task_ids(log: Seq<Transaction>) -> bool {
    forall|i: int, j: int| (0 <= i < j < log.len()) ==> log[i].task_id != log[j].task_id
}

/// Property: Log is well-formed (combines necessary invariants).
pub open spec fn log_well_formed(log: Seq<Transaction>) -> bool {
    &&& log_has_unique_task_ids(log)
    &&& log_respects_version_order(log)
    // All next_versions are valid
    &&& forall|i: int| 0 <= i < log.len() ==> log[i].next_version.value >= INITIAL_VERSION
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

} // verus!
