//! Sequential Reference Model for Refinement Proof
//!
//! Defines the specification of sequential execution that concurrent
//! deterministic execution must refine to.
//!
//! Uses the same `advance_head` operation as the ghost state boundary,
//! making the abstraction a direct projection.
#![cfg_attr(verus_keep_ghost, verus::trusted)]
use super::versions::advance_head;
use crate::framework::types::*;
use vstd::imap::IMap;
use vstd::iset::ISet;
use vstd::prelude::*;
use vstd::seq::Seq;

verus! {

// =============================================================================
// TRANSACTION DEFINITION
// =============================================================================
/// A transaction in the reference log.
///
/// Uses the full access set (reads and writes; no input versions — ghost versioning
/// is abstract and per-object).
pub struct Transaction {
    pub task_id: TaskId,
    pub access_set: ISet<ObjId>,
}

// =============================================================================
// EXECUTION STATE
// =============================================================================
/// Abstract execution state for the sequential model.
pub struct ExecutionState {
    pub object_versions: IMap<ObjId, SeqNum>,
    pub executed_tasks: ISet<TaskId>,
}

impl ExecutionState {
    /// Initial state: no objects have versions, no tasks executed.
    pub open spec fn init() -> ExecutionState {
        ExecutionState { object_versions: IMap::empty(), executed_tasks: ISet::empty() }
    }

    /// Get the current version of an object.
    pub open spec fn get_version(self, obj_id: ObjId) -> SeqNum {
        if self.object_versions.contains_key(obj_id) {
            self.object_versions[obj_id]
        } else {
            SeqNum { value: INITIAL_VERSION }
        }
    }

    /// State invariant: all tracked versions are above initial.
    pub open spec fn well_formed(self) -> bool {
        forall|obj: ObjId|
            #![auto]
            self.object_versions.contains_key(obj) ==> self.object_versions[obj].value
                > INITIAL_VERSION
    }
}

// =============================================================================
// SEQUENTIAL EXECUTION SEMANTICS
// =============================================================================
/// Execute a single transaction, updating the state.
///
/// Reuses `advance_head` from versions.rs — the sequential model and the
/// ghost state use the same +1 advancement.
pub open spec fn sequential_step(state: ExecutionState, txn: Transaction) -> ExecutionState {
    ExecutionState {
        object_versions: advance_head(state.object_versions, txn.access_set),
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

// =============================================================================
// LOG PROPERTIES
// =============================================================================
/// ISet of task IDs appearing in a log.
pub open spec fn log_task_ids(log: Seq<Transaction>) -> ISet<TaskId> {
    ISet::new(|tid: TaskId| exists|i: int| 0 <= i < log.len() && #[trigger] log[i].task_id == tid)
}

/// All transactions in log have unique task IDs.
pub open spec fn log_has_unique_task_ids(log: Seq<Transaction>) -> bool {
    forall|i: int, j: int| #![auto] (0 <= i < j < log.len()) ==> log[i].task_id != log[j].task_id
}

/// Log is well-formed (unique task IDs).
pub open spec fn log_well_formed(log: Seq<Transaction>) -> bool {
    log_has_unique_task_ids(log)
}

// =============================================================================
// PER-OBJECT ACCESS COUNT
// =============================================================================
/// Number of transactions in `log` whose access set contains `obj`.
///
/// After running `log`, the committed version of `obj` is
/// `INITIAL_VERSION + access_count(log, obj)` (see
/// [`lemma_seq_exec_version_is_access_count`](crate::framework::proof::sequential::lemma_seq_exec_version_is_access_count)).
pub open spec fn access_count(log: Seq<Transaction>, obj: ObjId) -> nat
    decreases log.len(),
{
    if log.len() == 0 {
        0
    } else {
        access_count(log.drop_last(), obj) + if log.last().access_set.contains(obj) {
            1nat
        } else {
            0nat
        }
    }
}

/// Position of the last accessor in this prefix, or the initial state if absent.
pub open spec fn last_accessor(log: Seq<Transaction>, obj: ObjId) -> Option<int>
    decreases log.len(),
{
    if log.len() == 0 {
        None
    } else if log.last().access_set.contains(obj) {
        Some(log.len() as int - 1)
    } else {
        last_accessor(log.drop_last(), obj)
    }
}

} // verus!
