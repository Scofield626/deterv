//! Sequential Reference Model for Refinement Proof
//!
//! Defines the specification of sequential execution that concurrent
//! deterministic execution must refine to.
//!
//! Uses the same `advance_head` operation as the ghost state boundary,
//! making the abstraction a direct projection.
use super::versions::{advance_head, head_version};
use crate::framework::types::*;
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
/// Uses the full access set (reads and writes; no input versions — ghost versioning
/// is abstract and per-object).
pub struct Transaction {
    pub task_id: TaskId,
    pub access_set: Set<ObjId>,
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
/// Sequential step updates get_version for accessed objects and preserves otherwise.
pub proof fn lemma_sequential_step_get_version(state: ExecutionState, txn: Transaction, obj: ObjId)
    ensures
        if txn.access_set.contains(obj) {
            sequential_step(state, txn).get_version(obj) == state.get_version(obj).next_spec()
        } else {
            sequential_step(state, txn).get_version(obj) == state.get_version(obj)
        },
{
    let new_versions = advance_head(state.object_versions, txn.access_set);
    if txn.access_set.contains(obj) {
        // advance_head domain: accesses.contains(obj) so new_versions.contains_key(obj)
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
            // obj not in domain of advance_head (no accesses, no existing key)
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
            txn.access_set.contains(o) && state.object_versions.contains_key(o)
                ==> state.object_versions[o].value < MAX_VERSION,
    ensures
        sequential_step(state, txn).well_formed(),
{
    let new_versions = advance_head(state.object_versions, txn.access_set);
    assert forall|obj: ObjId|
        #![auto]
        new_versions.contains_key(obj) implies new_versions[obj].value > INITIAL_VERSION by {
        if txn.access_set.contains(obj) {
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
            // preserved from state.object_versions (obj must be in old domain, not in accesses)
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
/// `lemma_seq_exec_version_is_access_count`).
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

/// An input version identifies either genesis or the last earlier access.
/// The last accessor's output count equals this prefix's input count.
pub proof fn lemma_last_accessor(log: Seq<Transaction>, obj: ObjId)
    ensures
        match last_accessor(log, obj) {
            None => access_count(log, obj) == 0 && forall|i: int|
                0 <= i < log.len() ==> !#[trigger] log[i].access_set.contains(obj),
            Some(p) => 0 <= p < log.len() && log[p].access_set.contains(obj) && access_count(
                log,
                obj,
            ) == access_count(log.take(p), obj) + 1 && forall|i: int|
                p < i < log.len() ==> !#[trigger] log[i].access_set.contains(obj),
        },
    decreases log.len(),
{
    broadcast use vstd::seq::group_seq_axioms;

    if log.len() > 0 {
        let prefix = log.drop_last();
        if log.last().access_set.contains(obj) {
            assert(prefix == log.take(log.len() as int - 1));
        } else {
            lemma_last_accessor(prefix, obj);
            match last_accessor(prefix, obj) {
                None => {
                    assert forall|i: int|
                        0 <= i < log.len() implies !#[trigger] log[i].access_set.contains(obj) by {
                        if i < prefix.len() {
                            assert(prefix[i] == log[i]);
                        }
                    }
                },
                Some(p) => {
                    assert(prefix.take(p) =~= log.take(p));
                    assert forall|i: int|
                        p < i < log.len() implies !#[trigger] log[i].access_set.contains(obj) by {
                        if i < prefix.len() {
                            assert(prefix[i] == log[i]);
                        }
                    }
                },
            }
        }
    }
}

/// `access_count` is monotone under `drop_last` (prefix has no more accesses).
pub proof fn lemma_access_count_drop_last(log: Seq<Transaction>, obj: ObjId)
    requires
        log.len() > 0,
    ensures
        access_count(log.drop_last(), obj) <= access_count(log, obj),
{
}

/// The sequential model's committed version for `obj` is exactly
/// `INITIAL_VERSION + access_count(log, obj)`.
///
/// This reuses `lemma_sequential_step_get_version` step-wise. The no-overflow
/// precondition keeps the `+1` advances from wrapping `u64`.
pub proof fn lemma_seq_exec_version_is_access_count(log: Seq<Transaction>, obj: ObjId)
    requires
        INITIAL_VERSION + access_count(log, obj) <= MAX_VERSION,
    ensures
        sequential_execution(log).get_version(obj).value == INITIAL_VERSION + access_count(
            log,
            obj,
        ),
    decreases log.len(),
{
    if log.len() == 0 {
        assert(sequential_execution(log) == ExecutionState::init());
        assert(sequential_execution(log).get_version(obj).value == INITIAL_VERSION);
    } else {
        let prefix = log.drop_last();
        let last = log.last();
        lemma_access_count_drop_last(log, obj);
        lemma_seq_exec_version_is_access_count(prefix, obj);
        let prefix_state = sequential_execution(prefix);
        lemma_sequential_step_get_version(prefix_state, last, obj);
        assert(sequential_execution(log) == sequential_step(prefix_state, last));
        if last.access_set.contains(obj) {
            assert(access_count(log, obj) == access_count(prefix, obj) + 1);
            // prefix value == INITIAL + access_count(prefix) and +1 does not overflow.
            assert(prefix_state.get_version(obj).value + 1 <= MAX_VERSION);
            assert(sequential_step(prefix_state, last).get_version(obj).value
                == prefix_state.get_version(obj).value + 1);
        } else {
            assert(access_count(log, obj) == access_count(prefix, obj));
        }
    }
}

/// Bounded access counts preserve the reference model's version invariant.
pub proof fn lemma_sequential_execution_well_formed(log: Seq<Transaction>)
    requires
        forall|obj: ObjId| #[trigger] access_count(log, obj) + INITIAL_VERSION <= MAX_VERSION,
    ensures
        sequential_execution(log).well_formed(),
    decreases log.len(),
{
    if log.len() > 0 {
        let prefix = log.drop_last();
        assert forall|obj: ObjId| #[trigger]
            access_count(prefix, obj) + INITIAL_VERSION <= MAX_VERSION by {
            lemma_access_count_drop_last(log, obj);
        }
        lemma_sequential_execution_well_formed(prefix);
        assert forall|obj: ObjId|
            #![auto]
            log.last().access_set.contains(obj) && sequential_execution(
                prefix,
            ).object_versions.contains_key(obj) implies sequential_execution(
            prefix,
        ).object_versions[obj].value < MAX_VERSION by {
            lemma_seq_exec_version_is_access_count(prefix, obj);
            assert(access_count(log, obj) == access_count(prefix, obj) + 1);
        }
        lemma_sequential_step_preserves_well_formed(sequential_execution(prefix), log.last());
    }
}

} // verus!
