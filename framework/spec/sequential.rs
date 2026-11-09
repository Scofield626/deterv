//! The registration log: each task's access set, in order, and per-object access counts.
#![cfg_attr(verus_keep_ghost, verus::trusted)]
use crate::framework::types::*;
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
