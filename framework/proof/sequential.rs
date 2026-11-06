//! Lemmas for the sequential version and task-completion model.
use crate::framework::spec::sequential::*;
use crate::framework::spec::versions::{advance_head, head_version};
use crate::framework::types::*;
use vstd::prelude::*;

verus! {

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

/// Sequential execution's executed_tasks equals the set of log task IDs.
pub proof fn lemma_sequential_execution_executed_tasks(log: Seq<Transaction>)
    ensures
        sequential_execution(log).executed_tasks == log_task_ids(log),
    decreases log.len(),
{
    if log.len() == 0 {
        assert(sequential_execution(log) == ExecutionState::init());
        assert(log_task_ids(log) =~= ISet::<TaskId>::empty());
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

/// A log prefix has no more accesses than the log.
pub proof fn lemma_access_count_take(log: Seq<Transaction>, k: int, obj: ObjId)
    requires
        0 <= k <= log.len(),
    ensures
        access_count(log.take(k), obj) <= access_count(log, obj),
    decreases log.len() - k,
{
    if k == log.len() {
        assert(log.take(k) =~= log);
    } else {
        lemma_access_count_take(log, k + 1, obj);
        assert(log.take(k + 1).drop_last() =~= log.take(k));
    }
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
