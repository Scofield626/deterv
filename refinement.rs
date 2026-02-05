// Copyright (c) Mysten Labs, Inc.
// SPDX-License-Identifier: Apache-2.0
//! Forward Simulation Refinement Proof (Phase 2)
//!
//! This module proves that concurrent deterministic execution **refines** to
//! sequential log execution. Each concurrent commit step corresponds to a
//! sequential step, establishing the refinement theorem.
//!
//! # Key Concepts
//!
//! - **Abstraction Function**: Maps concrete (concurrent) state to abstract (sequential) state
//! - **Forward Simulation**: Each concrete step can be matched by an abstract step
//! - **Refinement**: Implementation ≈ specification
//!
//! # Proof Strategy
//!
//! 1. Define abstraction function from (DependencyController, TaskState) → ExecutionState
//! 2. Prove that each `complete_and_notify` step simulates a `sequential_step`
//! 3. Use next-writer capabilities to show version correspondence
use super::concurrent_map::ConcurrentMapSpec;
use super::get_prior_deps::DependencyControllerSpec;
use super::next_writer::{has_capability_for_key, next_writer_monotone};
use super::sequential_model::{
    lemma_sequential_execution_take_step, lemma_sequential_step_preserves_unwritten,
    lemma_sequential_step_writes_object, log_respects_version_order, log_task_ids, log_well_formed,
    sequential_execution, sequential_step, txn_versions_well_formed, ExecutionState, Transaction,
};
use super::task_ordering::TaskState;
use super::types::*;
use vstd::map::Map;
use vstd::prelude::*;
use vstd::relations::*;
use vstd::seq::Seq;
use vstd::set::Set;

verus! {

// =============================================================================
// ABSTRACTION FUNCTION
// =============================================================================
/// Abstraction function: Maps concurrent system state to sequential execution state.
///
/// Design Decision (Option B): Focus only on completed tasks.
/// The abstraction extracts:
/// - Object versions from completed tasks' effects
/// - The set of executed tasks
pub open spec fn abstraction(
    dep_controller: DependencyControllerSpec,
    task_state: TaskState,
) -> ExecutionState
    recommends
        dep_controller.obj_task_map.contents.dom().finite(),
        total_ordering(|a: SeqNum, b: SeqNum| seqnum_leq(a, b)),
{
    ExecutionState {
        object_versions: compute_committed_versions(
            dep_controller.obj_task_map.contents,
            task_state.completed_tasks,
        ),
        executed_tasks: task_state.completed_tasks,
    }
}

/// Task IDs appearing in the log prefix [0..n).
pub open spec fn log_prefix_task_ids(log: Seq<Transaction>, n: int) -> Set<TaskId> {
    Set::new(|tid: TaskId| exists|i: int| 0 <= i < n && log[i].task_id == tid)
}

/// Extends log_prefix_task_ids by one element.
pub proof fn lemma_log_prefix_task_ids_extend(log: Seq<Transaction>, n: int)
    requires
        0 <= n < log.len(),
    ensures
        log_prefix_task_ids(log, n + 1) == log_prefix_task_ids(log, n).insert(log[n].task_id),
{
    assert(log_prefix_task_ids(log, n + 1) =~= log_prefix_task_ids(log, n).insert(log[n].task_id))
        by {
        assert forall|tid: TaskId|
            log_prefix_task_ids(log, n + 1).contains(tid) implies log_prefix_task_ids(
            log,
            n,
        ).contains(tid) || tid == log[n].task_id by {
            let i = choose|i: int| 0 <= i < n + 1 && log[i].task_id == tid;
            if i < n {
                assert(log_prefix_task_ids(log, n).contains(tid));
            } else {
                assert(i == n);
                assert(tid == log[n].task_id);
            }
        }
        assert forall|tid: TaskId|
            log_prefix_task_ids(log, n).contains(tid) || tid
                == log[n].task_id implies log_prefix_task_ids(log, n + 1).contains(tid) by {
            if log_prefix_task_ids(log, n).contains(tid) {
                let i = choose|i: int| 0 <= i < n && log[i].task_id == tid;
                assert(0 <= i < n + 1);
                assert(log[i].task_id == tid);
            } else {
                assert(tid == log[n].task_id);
                assert(log_prefix_task_ids(log, n + 1).contains(tid)) by {
                    assert(0 <= n < n + 1);
                    assert(log[n].task_id == tid);
                }
            }
        }
    }
}

/// log_task_ids for a prefix equals log_prefix_task_ids.
pub proof fn lemma_log_task_ids_take(log: Seq<Transaction>, n: int)
    requires
        0 <= n <= log.len(),
    ensures
        log_task_ids(log.take(n as int)) == log_prefix_task_ids(log, n),
{
    assert(log_task_ids(log.take(n as int)) =~= log_prefix_task_ids(log, n)) by {
        assert forall|tid: TaskId|
            log_task_ids(log.take(n as int)).contains(tid) implies log_prefix_task_ids(
            log,
            n,
        ).contains(tid) by {
            let i = choose|i: int| 0 <= i < n && log.take(n as int)[i].task_id == tid;
            vstd::seq_lib::lemma_seq_take_index(log, n, i);
            assert(log[i].task_id == tid);
            assert(log_prefix_task_ids(log, n).contains(tid));
        }
        assert forall|tid: TaskId| log_prefix_task_ids(log, n).contains(tid) implies log_task_ids(
            log.take(n as int),
        ).contains(tid) by {
            let i = choose|i: int| 0 <= i < n && log[i].task_id == tid;
            vstd::seq_lib::lemma_seq_take_index(log, n, i);
            assert(log.take(n as int)[i].task_id == tid);
            assert(log_task_ids(log.take(n as int)).contains(tid));
        }
    }
}

/// Completed tasks match exactly the log prefix.
pub open spec fn completed_tasks_match_prefix(
    task_state: TaskState,
    log: Seq<Transaction>,
    executed_prefix_len: int,
) -> bool {
    task_state.completed_tasks == log_prefix_task_ids(log, executed_prefix_len)
}

/// Next-keys for a transaction: (obj, next_version) for each touched object.
pub open spec fn transaction_next_keys(txn: Transaction) -> Set<ObjKey> {
    Set::new(
        |key: ObjKey|
            exists|i: int|
                0 <= i < txn.obj_versions.len() && key == (txn.obj_versions[i].0, txn.next_version),
    )
}

/// Characterize transaction_next_keys membership.
pub proof fn lemma_transaction_next_keys_characterization(txn: Transaction, key: ObjKey)
    ensures
        transaction_next_keys(txn).contains(key) ==> key.1 == txn.next_version && txn.writes_object(
            key.0,
        ),
{
    if transaction_next_keys(txn).contains(key) {
        let i = choose|i: int|
            0 <= i < txn.obj_versions.len() && key == (txn.obj_versions[i].0, txn.next_version);
        assert(key.1 == txn.next_version);
        assert(txn.writes_object(key.0));
    }
}

/// Map contains all next-keys for a transaction.
pub open spec fn map_contains_transaction_keys(map: Map<ObjKey, TaskId>, txn: Transaction) -> bool {
    forall|key: ObjKey| #[trigger]
        transaction_next_keys(txn).contains(key) ==> map.contains_key(key) && map[key]
            == txn.task_id
}

/// All keys in the map mapped to txn.task_id are exactly its next-keys.
pub open spec fn map_keys_exact_for_txn(map: Map<ObjKey, TaskId>, txn: Transaction) -> bool {
    forall|key: ObjKey| #[trigger]
        map.contains_key(key) && map[key] == txn.task_id ==> transaction_next_keys(txn).contains(
            key,
        )
}

/// Map matches log prefix: each transaction's next-keys are present (and only those keys map to it).
pub open spec fn map_matches_log_prefix(
    map: Map<ObjKey, TaskId>,
    log: Seq<Transaction>,
    executed_prefix_len: int,
) -> bool {
    forall|i: int|
        0 <= i < executed_prefix_len ==> map_contains_transaction_keys(map, log[i])
            && map_keys_exact_for_txn(map, log[i])
}

/// Helper: Compute the committed object versions from completed tasks.
///
/// For each object, find the maximum version that was committed by a completed task.
/// This requires scanning the next-writer map for entries where the task is completed.
pub open spec fn compute_committed_versions(
    next_writer_map: Map<ObjKey, TaskId>,
    completed_tasks: Set<TaskId>,
) -> Map<ObjId, SeqNum>
    recommends
        next_writer_map.dom().finite(),
        total_ordering(|a: SeqNum, b: SeqNum| seqnum_leq(a, b)),
{
    // For each object, find the max version committed by a completed task
    Map::new(
    // Domain: objects that have at least one version committed

        |o: ObjId| committed_versions_for_object(next_writer_map, completed_tasks, o).len() > 0,
        // Value: the maximum such version
        |o: ObjId| max_committed_version_for_object(next_writer_map, completed_tasks, o),
    )
}

/// Ordering on SeqNum values (by underlying u64).
pub open spec fn seqnum_leq(a: SeqNum, b: SeqNum) -> bool {
    a.value <= b.value
}

/// SeqNum ordering is a total order.
pub proof fn lemma_seqnum_leq_total()
    ensures
        total_ordering(|a: SeqNum, b: SeqNum| seqnum_leq(a, b)),
{
    assert forall|x: SeqNum| seqnum_leq(x, x) by {
        assert(x.value <= x.value);
    }
    assert forall|x: SeqNum, y: SeqNum| seqnum_leq(x, y) && seqnum_leq(y, x) implies x == y by {
        assert(x.value == y.value);
    }
    assert forall|x: SeqNum, y: SeqNum, z: SeqNum|
        seqnum_leq(x, y) && seqnum_leq(y, z) implies seqnum_leq(x, z) by {
        assert(x.value <= y.value);
        assert(y.value <= z.value);
        assert(x.value <= z.value);
    }
    assert forall|x: SeqNum, y: SeqNum| seqnum_leq(x, y) || seqnum_leq(y, x) by {
        if x.value <= y.value {
            assert(seqnum_leq(x, y));
        } else {
            assert(y.value < x.value);
            assert(seqnum_leq(y, x));
        }
    }
}

/// Any set is a subset of itself with one element inserted.
pub proof fn lemma_set_subset_insert<A>(s: Set<A>, a: A)
    ensures
        s.subset_of(s.insert(a)),
{
    assert forall|t: A| s.contains(t) implies s.insert(a).contains(t) by {
        if t == a {
            broadcast use vstd::set::axiom_set_insert_same;

            assert(s.insert(a).contains(t));
        } else {
            broadcast use vstd::set::axiom_set_insert_different;

            assert(s.insert(a).contains(t) == s.contains(t));
            assert(s.insert(a).contains(t));
        }
    }
}

/// If two finite sets are extensionally equal, they are either both empty or both non-empty.
pub proof fn lemma_set_len_pos_iff_equal<A>(s: Set<A>, t: Set<A>)
    requires
        s.finite(),
        t.finite(),
        s =~= t,
    ensures
        (s.len() > 0) <==> (t.len() > 0),
{
    if s.len() > 0 {
        broadcast use vstd::set::axiom_set_choose_len;

        let v = s.choose();
        assert(s.contains(v));
        assert(t.contains(v)) by {
            assert(s.contains(v) == t.contains(v));
        }
        broadcast use vstd::set::axiom_set_contains_len;

        assert(t.len() != 0);
    } else {
        if t.len() > 0 {
            broadcast use vstd::set::axiom_set_choose_len;

            let v = t.choose();
            assert(t.contains(v));
            assert(s.contains(v)) by {
                assert(s.contains(v) == t.contains(v));
            }
            broadcast use vstd::set::axiom_set_contains_len;

            assert(s.len() != 0);
            assert(false);
        }
    }
}

/// Set of committed versions for a given object.
/// Redefined to use Set::new with exists for better SMT automation.
pub open spec fn committed_versions_for_object(
    next_writer_map: Map<ObjKey, TaskId>,
    completed_tasks: Set<TaskId>,
    obj_id: ObjId,
) -> Set<SeqNum> {
    Set::new(
        |ver: SeqNum|
            exists|key: ObjKey|
                next_writer_map.dom().contains(key) && key.0 == obj_id && completed_tasks.contains(
                    next_writer_map[key],
                ) && key.1 == ver,
    )
}

/// Domain characterization for compute_committed_versions.
pub proof fn lemma_compute_committed_versions_domain(
    next_writer_map: Map<ObjKey, TaskId>,
    completed_tasks: Set<TaskId>,
    obj: ObjId,
)
    requires
        next_writer_map.dom().finite(),
        total_ordering(|a: SeqNum, b: SeqNum| seqnum_leq(a, b)),
    ensures
        compute_committed_versions(next_writer_map, completed_tasks).contains_key(obj)
            <==> committed_versions_for_object(next_writer_map, completed_tasks, obj).len() > 0,
{
    reveal(compute_committed_versions);
    broadcast use vstd::map_lib::lemma_map_new_domain;
    broadcast use vstd::set::axiom_set_new;

    let pred = |o: ObjId|
        committed_versions_for_object(next_writer_map, completed_tasks, o).len() > 0;
    let val = |o: ObjId| max_committed_version_for_object(next_writer_map, completed_tasks, o);
    vstd::map_lib::lemma_map_new_domain(pred, val);
    assert(compute_committed_versions(next_writer_map, completed_tasks).dom() == Set::new(
        |o: ObjId| pred(o),
    ));
    assert(compute_committed_versions(next_writer_map, completed_tasks).contains_key(obj)
        == compute_committed_versions(next_writer_map, completed_tasks).dom().contains(obj));
    assert(compute_committed_versions(next_writer_map, completed_tasks).dom().contains(obj)
        == Set::new(|o: ObjId| pred(o)).contains(obj));
    vstd::set::axiom_set_new(|o: ObjId| pred(o), obj);
    assert(Set::new(|o: ObjId| pred(o)).contains(obj) == pred(obj));
    assert(compute_committed_versions(next_writer_map, completed_tasks).contains_key(obj) == pred(
        obj,
    ));
}

/// Value characterization for compute_committed_versions at a key in its domain.
pub proof fn lemma_compute_committed_versions_value(
    map: Map<ObjKey, TaskId>,
    completed_tasks: Set<TaskId>,
    obj: ObjId,
)
    requires
        map.dom().finite(),
        total_ordering(|a: SeqNum, b: SeqNum| seqnum_leq(a, b)),
        committed_versions_for_object(map, completed_tasks, obj).len() > 0,
    ensures
        compute_committed_versions(map, completed_tasks)[obj] == max_committed_version_for_object(
            map,
            completed_tasks,
            obj,
        ),
{
    reveal(compute_committed_versions);
    broadcast use vstd::set::axiom_mk_map_index;
    broadcast use vstd::set::axiom_set_new;

    let pred = |o: ObjId| committed_versions_for_object(map, completed_tasks, o).len() > 0;
    assert(pred(obj));
    vstd::set::axiom_set_new(pred, obj);
    assert(Set::new(pred).contains(obj));
}

/// If the map is empty, compute_committed_versions has empty domain.
pub proof fn lemma_compute_committed_versions_empty(
    map: Map<ObjKey, TaskId>,
    completed_tasks: Set<TaskId>,
)
    requires
        map.dom() == Set::<ObjKey>::empty(),
    ensures
        forall|obj: ObjId| !compute_committed_versions(map, completed_tasks).contains_key(obj),
{
    assert forall|obj: ObjId|
        #![trigger compute_committed_versions(map, completed_tasks).contains_key(obj)]
        !compute_committed_versions(map, completed_tasks).contains_key(obj) by {
        assert(map.dom().finite()) by {
            broadcast use vstd::set::axiom_set_empty_finite;

            assert(Set::<ObjKey>::empty().finite());
            assert(map.dom() == Set::<ObjKey>::empty());
        }
        lemma_compute_committed_versions_domain(map, completed_tasks, obj);
        lemma_committed_versions_empty_len(map, completed_tasks, obj);
        assert(committed_versions_for_object(map, completed_tasks, obj).len() == 0);
        assert(!(committed_versions_for_object(map, completed_tasks, obj).len() > 0));
    }
}

/// Committed versions are finite when the map domain is finite.
pub proof fn lemma_committed_versions_finite(
    next_writer_map: Map<ObjKey, TaskId>,
    completed_tasks: Set<TaskId>,
    obj_id: ObjId,
)
    requires
        next_writer_map.dom().finite(),
    ensures
        committed_versions_for_object(next_writer_map, completed_tasks, obj_id).finite(),
{
    reveal(committed_versions_for_object);
    broadcast use vstd::set::axiom_set_new;
    // The key insight: committed_versions_for_object is a subset of filtered.map(|k| k.1)
    // where filtered = {key | key in dom && predicate(key)}

    let pred = |key: ObjKey| key.0 == obj_id && completed_tasks.contains(next_writer_map[key]);
    let filtered = next_writer_map.dom().filter(pred);

    // Prove filtered set is finite
    next_writer_map.dom().lemma_len_filter(pred);
    assert(filtered.finite());

    // Prove filtered.map(|k| k.1) is finite
    filtered.lemma_map_finite(|key: ObjKey| key.1);
    let mapped = filtered.map(|key: ObjKey| key.1);
    assert(mapped.finite());

    // Show committed_versions_for_object is subset of mapped
    // committed_versions_for_object.contains(ver) <==> exists|key| dom.contains(key) && pred(key) && key.1 == ver
    // mapped.contains(ver) <==> exists|key| filtered.contains(key) && key.1 == ver
    // These are equivalent since filtered = dom.filter(pred)
    assert(committed_versions_for_object(next_writer_map, completed_tasks, obj_id).subset_of(
        mapped,
    )) by {
        reveal(Set::map);
        reveal(Set::filter);
        broadcast use vstd::set::axiom_set_intersect;

        assert forall|ver: SeqNum|
            committed_versions_for_object(next_writer_map, completed_tasks, obj_id).contains(
                ver,
            ) implies mapped.contains(ver) by {
            vstd::set::axiom_set_new(
                |v: SeqNum|
                    exists|key: ObjKey|
                        next_writer_map.dom().contains(key) && key.0 == obj_id
                            && completed_tasks.contains(next_writer_map[key]) && key.1 == v,
                ver,
            );
            let key = choose|key: ObjKey|
                next_writer_map.dom().contains(key) && key.0 == obj_id && completed_tasks.contains(
                    next_writer_map[key],
                ) && key.1 == ver;
            vstd::set::axiom_set_intersect(next_writer_map.dom(), Set::new(pred), key);
            vstd::set::axiom_set_new(pred, key);
            assert(filtered.contains(key));
        }
    }

    // Finite set containing a subset means the subset is finite
    vstd::set_lib::lemma_set_subset_finite(
        committed_versions_for_object(next_writer_map, completed_tasks, obj_id),
        mapped,
    );
}

/// A task's next_version is at least all committed versions for an object.
pub open spec fn task_is_latest_for_object(
    map: Map<ObjKey, TaskId>,
    completed_tasks: Set<TaskId>,
    obj_id: ObjId,
    next_version: SeqNum,
) -> bool {
    forall|ver: SeqNum|
        map.contains_key((obj_id, ver)) && completed_tasks.contains(map[(obj_id, ver)])
            ==> ver.value <= next_version.value
}

/// A task's next_version is latest for all objects it touches.
pub open spec fn task_is_latest_for_objects(
    map: Map<ObjKey, TaskId>,
    completed_tasks: Set<TaskId>,
    obj_versions: Seq<(ObjId, SeqNum)>,
    next_version: SeqNum,
) -> bool {
    forall|i: int|
        0 <= i < obj_versions.len() ==> task_is_latest_for_object(
            map,
            completed_tasks,
            obj_versions[i].0,
            next_version,
        )
}

/// If txn writes obj, then "latest for objects" implies "latest for obj".
pub proof fn lemma_task_latest_for_object_from_writes(
    map: Map<ObjKey, TaskId>,
    completed_tasks: Set<TaskId>,
    txn: Transaction,
    obj: ObjId,
)
    requires
        txn.writes_object(obj),
        task_is_latest_for_objects(map, completed_tasks, txn.obj_versions, txn.next_version),
    ensures
        task_is_latest_for_object(map, completed_tasks, obj, txn.next_version),
{
    // Extract witness index from writes_object/touched_objects.
    let pred = |o: ObjId|
        exists|i: int| 0 <= i < txn.obj_versions.len() && txn.obj_versions[i].0 == o;
    assert(txn.writes_object(obj));
    reveal(Transaction::writes_object);
    reveal(Transaction::touched_objects);
    assert(txn.touched_objects().contains(obj));
    assert(txn.touched_objects() == Set::new(pred));
    vstd::set::axiom_set_new(pred, obj);
    assert(pred(obj));

    let i = choose|i: int| 0 <= i < txn.obj_versions.len() && txn.obj_versions[i].0 == obj;
    assert(0 <= i < txn.obj_versions.len());
    assert(txn.obj_versions[i].0 == obj);
    assert(task_is_latest_for_objects(map, completed_tasks, txn.obj_versions, txn.next_version));
    assert(task_is_latest_for_object(
        map,
        completed_tasks,
        txn.obj_versions[i].0,
        txn.next_version,
    ));
}

/// Max of a finite set after inserting a greatest element.
pub proof fn lemma_max_is_newest(versions: Set<SeqNum>, new_ver: SeqNum)
    requires
        versions.finite(),
        total_ordering(|a: SeqNum, b: SeqNum| seqnum_leq(a, b)),
        forall|v: SeqNum| versions.contains(v) ==> v.value <= new_ver.value,
    ensures
        versions.insert(new_ver).find_unique_maximal(|a: SeqNum, b: SeqNum| seqnum_leq(a, b))
            == new_ver,
{
    let new_set = versions.insert(new_ver);
    // new_set is finite and non-empty
    vstd::set_lib::lemma_set_insert_finite_iff(versions, new_ver);
    assert(new_set.finite());
    assert(new_set.contains(new_ver));
    assert(new_set.len() > 0) by {
        if new_set.len() == 0 {
            new_set.lemma_len0_is_empty();
            assert(false);
        }
    }

    // new_ver is a greatest element in new_set
    assert(vstd::relations::is_greatest(|a: SeqNum, b: SeqNum| seqnum_leq(a, b), new_ver, new_set))
        by {
        assert(new_set.contains(new_ver));
        assert forall|v: SeqNum| new_set.contains(v) implies seqnum_leq(v, new_ver) by {
            if v == new_ver {
                assert(seqnum_leq(v, new_ver));
            } else {
                assert(versions.contains(v));
                assert(v.value <= new_ver.value);
                assert(seqnum_leq(v, new_ver));
            }
        }
    }

    new_set.lemma_maximal_equivalent_greatest(|a: SeqNum, b: SeqNum| seqnum_leq(a, b), new_ver);
    new_set.find_unique_maximal_ensures(|a: SeqNum, b: SeqNum| seqnum_leq(a, b));
    assert(new_set.find_unique_maximal(|a: SeqNum, b: SeqNum| seqnum_leq(a, b)) == new_ver);
}

/// If a transaction writes an object, its next-version key is in transaction_next_keys.
pub proof fn lemma_transaction_next_keys_for_written_object(txn: Transaction, obj: ObjId)
    requires
        txn.writes_object(obj),
    ensures
        transaction_next_keys(txn).contains((obj, txn.next_version)),
{
    let i = choose|i: int| 0 <= i < txn.obj_versions.len() && txn.obj_versions[i].0 == obj;
    assert(transaction_next_keys(txn).contains((obj, txn.next_version))) by {
        assert(0 <= i < txn.obj_versions.len());
        assert((obj, txn.next_version) == (txn.obj_versions[i].0, txn.next_version));
    }
}

/// A committed key implies its version is in committed_versions_for_object.
pub proof fn lemma_committed_versions_contains_key(
    map: Map<ObjKey, TaskId>,
    completed_tasks: Set<TaskId>,
    obj: ObjId,
    key: ObjKey,
)
    requires
        map.dom().contains(key),
        key.0 == obj,
        completed_tasks.contains(map[key]),
    ensures
        committed_versions_for_object(map, completed_tasks, obj).contains(key.1),
{
    reveal(committed_versions_for_object);
    broadcast use vstd::set::axiom_set_new;
    // With the new definition: committed_versions_for_object.contains(ver) <==>
    //   exists|k| map.dom().contains(k) && k.0 == obj && completed_tasks.contains(map[k]) && k.1 == ver
    // We have key as our witness satisfying all conditions

    vstd::set::axiom_set_new(
        |ver: SeqNum|
            exists|k: ObjKey|
                map.dom().contains(k) && k.0 == obj && completed_tasks.contains(map[k]) && k.1
                    == ver,
        key.1,
    );

    assert(committed_versions_for_object(map, completed_tasks, obj).contains(key.1)) by {
        assert(map.dom().contains(key));
        assert(key.0 == obj);
        assert(completed_tasks.contains(map[key]));
        assert(key.1 == key.1);
    }
}

/// Any committed version has a corresponding key witness.
pub proof fn lemma_committed_versions_witness(
    map: Map<ObjKey, TaskId>,
    completed_tasks: Set<TaskId>,
    obj: ObjId,
    ver: SeqNum,
)
    ensures
        committed_versions_for_object(map, completed_tasks, obj).contains(ver) ==> exists|
            key: ObjKey,
        |
            map.dom().contains(key) && key.0 == obj && completed_tasks.contains(map[key]) && key.1
                == ver,
{
    if committed_versions_for_object(map, completed_tasks, obj).contains(ver) {
        reveal(committed_versions_for_object);
        broadcast use vstd::set::axiom_set_new;
        // With the new definition: committed_versions_for_object.contains(ver) <==>
        //   exists|k| map.dom().contains(k) && k.0 == obj && completed_tasks.contains(map[k]) && k.1 == ver
        // The exists is exactly what we need to prove, and it follows directly from membership

        vstd::set::axiom_set_new(
            |v: SeqNum|
                exists|k: ObjKey|
                    map.dom().contains(k) && k.0 == obj && completed_tasks.contains(map[k]) && k.1
                        == v,
            ver,
        );
    }
}

/// Committed versions are monotone in completed_tasks.
pub proof fn lemma_committed_versions_monotone(
    map: Map<ObjKey, TaskId>,
    completed_tasks: Set<TaskId>,
    completed_tasks2: Set<TaskId>,
    obj: ObjId,
)
    requires
        completed_tasks.subset_of(completed_tasks2),
    ensures
        committed_versions_for_object(map, completed_tasks, obj).subset_of(
            committed_versions_for_object(map, completed_tasks2, obj),
        ),
{
    assert forall|ver: SeqNum|
        #![trigger map.dom().contains((obj, ver))]
        committed_versions_for_object(map, completed_tasks, obj).contains(
            ver,
        ) implies committed_versions_for_object(map, completed_tasks2, obj).contains(ver) by {
        lemma_committed_versions_witness(map, completed_tasks, obj, ver);
        let key = choose|key: ObjKey|
            map.dom().contains(key) && key.0 == obj && completed_tasks.contains(map[key]) && key.1
                == ver;
        assert(map.dom().contains(key));
        assert(key.0 == obj);
        assert(completed_tasks.contains(map[key]));
        assert(key.1 == ver);
        assert(completed_tasks2.contains(map[key])) by {
            assert(completed_tasks.subset_of(completed_tasks2));
        }
        lemma_committed_versions_contains_key(map, completed_tasks2, obj, key);
        assert(committed_versions_for_object(map, completed_tasks2, obj).contains(ver));
    }
}

/// If the next-writer map is empty, no committed versions exist.
pub proof fn lemma_committed_versions_empty_len(
    map: Map<ObjKey, TaskId>,
    completed_tasks: Set<TaskId>,
    obj: ObjId,
)
    requires
        map.dom() == Set::<ObjKey>::empty(),
    ensures
        committed_versions_for_object(map, completed_tasks, obj).len() == 0,
{
    let versions = committed_versions_for_object(map, completed_tasks, obj);
    assert(map.dom().finite()) by {
        broadcast use vstd::set::axiom_set_empty_finite;

        assert(Set::<ObjKey>::empty().finite());
    }
    lemma_committed_versions_finite(map, completed_tasks, obj);
    assert forall|ver: SeqNum| !versions.contains(ver) by {
        if versions.contains(ver) {
            lemma_committed_versions_witness(map, completed_tasks, obj, ver);
            let key = choose|key: ObjKey|
                map.dom().contains(key) && key.0 == obj && completed_tasks.contains(map[key])
                    && key.1 == ver;
            assert(map.dom().contains(key));
            assert(false);
        }
    }
    if versions.len() != 0 {
        broadcast use vstd::set::axiom_set_choose_len;

        let v = versions.choose();
        assert(versions.contains(v));
        assert(false);
    }
    assert(versions.len() == 0);
}

/// Completing a task adds exactly its next_version to the committed set for touched objects.
pub proof fn lemma_committed_versions_after_complete(
    map: Map<ObjKey, TaskId>,
    completed_tasks: Set<TaskId>,
    txn: Transaction,
)
    requires
        map_contains_transaction_keys(map, txn),
        map_keys_exact_for_txn(map, txn),
    ensures
        forall|obj: ObjId|
            committed_versions_for_object(map, completed_tasks.insert(txn.task_id), obj) == (
            if txn.writes_object(obj) {
                committed_versions_for_object(map, completed_tasks, obj).insert(txn.next_version)
            } else {
                committed_versions_for_object(map, completed_tasks, obj)
            }),
{
    assert forall|obj: ObjId|
        {
            committed_versions_for_object(map, completed_tasks.insert(txn.task_id), obj) == (
            if txn.writes_object(obj) {
                committed_versions_for_object(map, completed_tasks, obj).insert(txn.next_version)
            } else {
                committed_versions_for_object(map, completed_tasks, obj)
            })
        } by {
        let new_set = committed_versions_for_object(map, completed_tasks.insert(txn.task_id), obj);
        let old_set = committed_versions_for_object(map, completed_tasks, obj);
        assert(old_set == committed_versions_for_object(map, completed_tasks, obj));
        assert(new_set == committed_versions_for_object(
            map,
            completed_tasks.insert(txn.task_id),
            obj,
        ));

        if txn.writes_object(obj) {
            let key = (obj, txn.next_version);
            lemma_transaction_next_keys_for_written_object(txn, obj);
            assert(transaction_next_keys(txn).contains(key));
            assert(map_contains_transaction_keys(map, txn));
            assert(map.contains_key(key) && map[key] == txn.task_id) by {
                assert(map_contains_transaction_keys(map, txn));
                assert(transaction_next_keys(txn).contains(key));
            }
            assert(map.contains_key(key));
            assert(map[key] == txn.task_id);
            assert(map.dom().contains(key)) by {
                assert(map.contains_key(key));
            }
            assert(key.0 == obj);
            broadcast use vstd::set::axiom_set_insert_same;

            assert(completed_tasks.insert(txn.task_id).contains(txn.task_id));
            assert(completed_tasks.insert(txn.task_id).contains(map[key])) by {
                assert(map[key] == txn.task_id);
            }
            assert(key.1 == txn.next_version);
            assert(map.contains_key(key));
            assert(map.dom().contains(key));
            assert(key.0 == obj);
            assert(completed_tasks.insert(txn.task_id).contains(map[key]));
            assert(committed_versions_for_object(
                map,
                completed_tasks.insert(txn.task_id),
                obj,
            ).contains(key.1)) by {
                assert(map.dom().contains(key));
                assert(key.0 == obj);
                assert(completed_tasks.insert(txn.task_id).contains(map[key]));
                lemma_committed_versions_contains_key(
                    map,
                    completed_tasks.insert(txn.task_id),
                    obj,
                    key,
                );
            }
            assert(key.1 == txn.next_version);
            assert(new_set.contains(txn.next_version)) by {
                assert(new_set == committed_versions_for_object(
                    map,
                    completed_tasks.insert(txn.task_id),
                    obj,
                ));
                assert(committed_versions_for_object(
                    map,
                    completed_tasks.insert(txn.task_id),
                    obj,
                ).contains(key.1));
                assert(key.1 == txn.next_version);
            }

            assert forall|ver: SeqNum| new_set.contains(ver) implies old_set.contains(ver) || ver
                == txn.next_version by {
                if new_set.contains(ver) && !old_set.contains(ver) {
                    lemma_committed_versions_witness(
                        map,
                        completed_tasks.insert(txn.task_id),
                        obj,
                        ver,
                    );
                    let key = choose|key: ObjKey|
                        map.dom().contains(key) && key.0 == obj && completed_tasks.insert(
                            txn.task_id,
                        ).contains(map[key]) && key.1 == ver;
                    assert(map.dom().contains(key));
                    assert(key.0 == obj);
                    assert(completed_tasks.insert(txn.task_id).contains(map[key]));
                    assert(key.1 == ver);
                    if completed_tasks.contains(map[key]) {
                        assert(key.1 == ver);
                        assert(map.contains_key(key));
                        assert(map.dom().contains(key));
                        assert(key.0 == obj);
                        assert(completed_tasks.contains(map[key]));
                        assert(committed_versions_for_object(map, completed_tasks, obj).contains(
                            key.1,
                        )) by {
                            assert(map.dom().contains(key));
                            assert(key.0 == obj);
                            assert(completed_tasks.contains(map[key]));
                            lemma_committed_versions_contains_key(map, completed_tasks, obj, key);
                        }
                        assert(key.1 == ver);
                        assert(old_set.contains(ver)) by {
                            assert(old_set == committed_versions_for_object(
                                map,
                                completed_tasks,
                                obj,
                            ));
                            assert(committed_versions_for_object(
                                map,
                                completed_tasks,
                                obj,
                            ).contains(key.1));
                            assert(key.1 == ver);
                        }
                        assert(false);
                    }
                    assert(!completed_tasks.contains(map[key]));
                    assert(map[key] == txn.task_id) by {
                        if map[key] != txn.task_id {
                            assert(!completed_tasks.insert(txn.task_id).contains(map[key])) by {
                                assert(completed_tasks.insert(txn.task_id).contains(map[key]) == (
                                completed_tasks.contains(map[key]) || map[key] == txn.task_id));
                            }
                            assert(false);
                        }
                    }
                    assert(map.contains_key(key));
                    assert(map_keys_exact_for_txn(map, txn));
                    assert(transaction_next_keys(txn).contains(key));
                    lemma_transaction_next_keys_characterization(txn, key);
                    assert(ver == txn.next_version);
                }
            }

            assert forall|ver: SeqNum|
                old_set.insert(txn.next_version).contains(ver) implies new_set.contains(ver) by {
                if old_set.contains(ver) {
                    lemma_set_subset_insert(completed_tasks, txn.task_id);
                    lemma_committed_versions_monotone(
                        map,
                        completed_tasks,
                        completed_tasks.insert(txn.task_id),
                        obj,
                    );
                    assert(new_set.contains(ver));
                } else {
                    assert(ver == txn.next_version);
                    assert(new_set.contains(txn.next_version));
                }
            }
            assert(old_set.insert(txn.next_version) =~= new_set);
        } else {
            assert forall|ver: SeqNum| new_set.contains(ver) implies old_set.contains(ver) by {
                lemma_committed_versions_witness(
                    map,
                    completed_tasks.insert(txn.task_id),
                    obj,
                    ver,
                );
                let key = choose|key: ObjKey|
                    map.dom().contains(key) && key.0 == obj && completed_tasks.insert(
                        txn.task_id,
                    ).contains(map[key]) && key.1 == ver;
                assert(map.dom().contains(key));
                assert(key.0 == obj);
                assert(completed_tasks.insert(txn.task_id).contains(map[key]));
                assert(key.1 == ver);
                if completed_tasks.contains(map[key]) {
                    lemma_committed_versions_contains_key(map, completed_tasks, obj, key);
                    assert(old_set.contains(ver));
                } else {
                    assert(map[key] == txn.task_id) by {
                        if map[key] != txn.task_id {
                            assert(!completed_tasks.insert(txn.task_id).contains(map[key])) by {
                                assert(completed_tasks.insert(txn.task_id).contains(map[key]) == (
                                completed_tasks.contains(map[key]) || map[key] == txn.task_id));
                            }
                            assert(false);
                        }
                    }
                    assert(map_keys_exact_for_txn(map, txn));
                    assert(transaction_next_keys(txn).contains(key));
                    lemma_transaction_next_keys_characterization(txn, key);
                    assert(false);
                }
            }
            assert forall|ver: SeqNum| old_set.contains(ver) implies new_set.contains(ver) by {
                lemma_set_subset_insert(completed_tasks, txn.task_id);
                lemma_committed_versions_monotone(
                    map,
                    completed_tasks,
                    completed_tasks.insert(txn.task_id),
                    obj,
                );
                assert(new_set.contains(ver));
            }
            assert(new_set =~= old_set);
        }
    }
}

/// If txn writes obj, completing it makes the committed set for obj non-empty.
pub proof fn lemma_committed_versions_nonempty_after_complete_for_write(
    map: Map<ObjKey, TaskId>,
    completed_tasks: Set<TaskId>,
    txn: Transaction,
    obj: ObjId,
)
    requires
        map_contains_transaction_keys(map, txn),
        map_keys_exact_for_txn(map, txn),
        map.dom().finite(),
        txn.writes_object(obj),
    ensures
        committed_versions_for_object(map, completed_tasks.insert(txn.task_id), obj).len() > 0,
{
    lemma_committed_versions_after_complete(map, completed_tasks, txn);
    let new_set = committed_versions_for_object(map, completed_tasks.insert(txn.task_id), obj);
    let old_set = committed_versions_for_object(map, completed_tasks, obj);
    assert(new_set == old_set.insert(txn.next_version));

    // old_set finite implies new_set finite after insert
    lemma_committed_versions_finite(map, completed_tasks, obj);
    assert(old_set.finite());
    vstd::set_lib::lemma_set_insert_finite_iff(old_set, txn.next_version);
    assert(new_set.finite());

    // new_set contains txn.next_version, hence non-empty
    broadcast use vstd::set::axiom_set_insert_same;

    assert(new_set.contains(txn.next_version));
    broadcast use vstd::set::axiom_set_contains_len;

    assert(new_set.len() != 0);
}

/// For a written object, the max committed version after completion is txn.next_version.
pub proof fn lemma_committed_versions_max_after_complete_for_write(
    map: Map<ObjKey, TaskId>,
    completed_tasks: Set<TaskId>,
    txn: Transaction,
    obj: ObjId,
)
    requires
        map_contains_transaction_keys(map, txn),
        map_keys_exact_for_txn(map, txn),
        map.dom().finite(),
        total_ordering(|a: SeqNum, b: SeqNum| seqnum_leq(a, b)),
        txn.writes_object(obj),
        task_is_latest_for_objects(map, completed_tasks, txn.obj_versions, txn.next_version),
    ensures
        committed_versions_for_object(map, completed_tasks.insert(txn.task_id), obj).len() > 0,
        max_committed_version_for_object(map, completed_tasks.insert(txn.task_id), obj)
            == txn.next_version,
{
    // Non-emptiness of the committed set after completion.
    lemma_committed_versions_nonempty_after_complete_for_write(map, completed_tasks, txn, obj);

    // Show all prior committed versions are <= next_version.
    let old_set = committed_versions_for_object(map, completed_tasks, obj);
    lemma_committed_versions_finite(map, completed_tasks, obj);
    assert(old_set.finite());
    lemma_task_latest_for_object_from_writes(map, completed_tasks, txn, obj);
    assert(task_is_latest_for_object(map, completed_tasks, obj, txn.next_version));
    assert forall|v: SeqNum| old_set.contains(v) implies v.value <= txn.next_version.value by {
        let key = choose|key: ObjKey|
            map.dom().contains(key) && key.0 == obj && completed_tasks.contains(map[key]) && key.1
                == v;
        assert(task_is_latest_for_object(map, completed_tasks, obj, txn.next_version));
    }

    // After completion, committed set is old_set ∪ {next_version}.
    lemma_committed_versions_after_complete(map, completed_tasks, txn);
    let new_set = committed_versions_for_object(map, completed_tasks.insert(txn.task_id), obj);
    assert(new_set == old_set.insert(txn.next_version));

    // Therefore the max of the new set is next_version.
    lemma_max_is_newest(old_set, txn.next_version);
    reveal(max_committed_version_for_object);
    assert(max_committed_version_for_object(map, completed_tasks.insert(txn.task_id), obj)
        == new_set.find_unique_maximal(|a: SeqNum, b: SeqNum| seqnum_leq(a, b)));
    assert(max_committed_version_for_object(map, completed_tasks.insert(txn.task_id), obj)
        == txn.next_version);
}

/// For a non-written object, compute_committed_versions preserves domain and value.
pub proof fn lemma_compute_committed_versions_preserves_nonwrite(
    map: Map<ObjKey, TaskId>,
    completed_tasks: Set<TaskId>,
    txn: Transaction,
    obj: ObjId,
)
    requires
        map_contains_transaction_keys(map, txn),
        map_keys_exact_for_txn(map, txn),
        map.dom().finite(),
        total_ordering(|a: SeqNum, b: SeqNum| seqnum_leq(a, b)),
        !txn.writes_object(obj),
    ensures
        compute_committed_versions(map, completed_tasks.insert(txn.task_id)).contains_key(obj)
            <==> compute_committed_versions(map, completed_tasks).contains_key(obj),
        compute_committed_versions(map, completed_tasks.insert(txn.task_id)).contains_key(obj)
            ==> compute_committed_versions(map, completed_tasks.insert(txn.task_id))[obj]
            == compute_committed_versions(map, completed_tasks)[obj],
{
    lemma_committed_versions_after_complete(map, completed_tasks, txn);
    let new_set = committed_versions_for_object(map, completed_tasks.insert(txn.task_id), obj);
    let old_set = committed_versions_for_object(map, completed_tasks, obj);
    assert(new_set == old_set);

    lemma_committed_versions_finite(map, completed_tasks, obj);
    lemma_committed_versions_finite(map, completed_tasks.insert(txn.task_id), obj);
    assert(new_set.finite());
    assert(old_set.finite());

    lemma_compute_committed_versions_domain(map, completed_tasks.insert(txn.task_id), obj);
    lemma_compute_committed_versions_domain(map, completed_tasks, obj);
    assert((new_set.len() > 0) <==> (old_set.len() > 0)) by {
        lemma_set_len_pos_iff_equal(new_set, old_set);
    }

    // Domain equivalence follows from len equivalence.
    assert(compute_committed_versions(map, completed_tasks.insert(txn.task_id)).contains_key(obj)
        <==> compute_committed_versions(map, completed_tasks).contains_key(obj));

    if compute_committed_versions(map, completed_tasks.insert(txn.task_id)).contains_key(obj) {
        assert(new_set.len() > 0);
        assert(old_set.len() > 0);
        lemma_compute_committed_versions_value(map, completed_tasks.insert(txn.task_id), obj);
        lemma_compute_committed_versions_value(map, completed_tasks, obj);
        assert(max_committed_version_for_object(map, completed_tasks.insert(txn.task_id), obj)
            == max_committed_version_for_object(map, completed_tasks, obj)) by {
            reveal(max_committed_version_for_object);
            assert(new_set == old_set);
        }
    }
}

/// Derive latest-version property from log order and prefix completion.
pub proof fn lemma_task_is_latest_from_log(
    map: Map<ObjKey, TaskId>,
    completed_tasks: Set<TaskId>,
    log: Seq<Transaction>,
    prefix_len: int,
    txn: Transaction,
)
    requires
        log_well_formed(log),
        0 <= prefix_len < log.len(),
        log[prefix_len] == txn,
        completed_tasks == log_prefix_task_ids(log, prefix_len),
        map_matches_log_prefix(map, log, prefix_len),
    ensures
        task_is_latest_for_objects(map, completed_tasks, txn.obj_versions, txn.next_version),
{
    assert forall|i: int| 0 <= i < txn.obj_versions.len() implies task_is_latest_for_object(
        map,
        completed_tasks,
        txn.obj_versions[i].0,
        txn.next_version,
    ) by {
        let obj = txn.obj_versions[i].0;
        assert forall|ver: SeqNum|
            map.contains_key((obj, ver)) && completed_tasks.contains(
                map[(obj, ver)],
            ) implies ver.value <= txn.next_version.value by {
            let task = map[(obj, ver)];
            let j = choose|j: int| 0 <= j < prefix_len && log[j].task_id == task;
            // This task appears in the prefix and writes obj with next_version = ver
            assert(map_matches_log_prefix(map, log, prefix_len));
            assert(map_keys_exact_for_txn(map, log[j]));
            assert(transaction_next_keys(log[j]).contains((obj, ver)));
            lemma_transaction_next_keys_characterization(log[j], (obj, ver));
            // Log order implies earlier writers have smaller versions
            assert(log[j].writes_object(obj));
            assert(log[prefix_len].writes_object(obj));
            assert(log_respects_version_order(log));
            assert(log[j].next_version.value < txn.next_version.value);
        }
    }
}

/// Abstraction produces a well-formed execution state under log/map consistency.
pub proof fn lemma_abstraction_well_formed_from_log(
    dep_controller: DependencyControllerSpec,
    task_state: TaskState,
    log: Seq<Transaction>,
    executed_prefix_len: int,
)
    requires
        log_well_formed(log),
        0 <= executed_prefix_len <= log.len(),
        completed_tasks_match_prefix(task_state, log, executed_prefix_len),
        map_matches_log_prefix(dep_controller.obj_task_map.contents, log, executed_prefix_len),
        dep_controller.obj_task_map.contents.dom().finite(),
    ensures
        abstraction(dep_controller, task_state).well_formed(),
{
    assert forall|obj: ObjId|
        abstraction(dep_controller, task_state).object_versions.contains_key(
            obj,
        ) implies abstraction(dep_controller, task_state).object_versions[obj].value
        > INITIAL_VERSION by {
        let map = dep_controller.obj_task_map.contents;
        let completed = task_state.completed_tasks;
        assert(map == dep_controller.obj_task_map.contents);
        assert(abstraction(dep_controller, task_state).object_versions.contains_key(obj));
        lemma_compute_committed_versions_domain(map, completed, obj);
        assert(committed_versions_for_object(map, completed, obj).len() > 0);
        lemma_committed_versions_finite(map, completed, obj);
        let versions = committed_versions_for_object(map, completed, obj);
        assert forall|v: SeqNum| #[trigger] versions.contains(v) implies v.value
            > INITIAL_VERSION by {
            lemma_committed_versions_witness(map, completed, obj, v);
            let key = choose|key: ObjKey|
                map.dom().contains(key) && key.0 == obj && completed.contains(map[key]) && key.1
                    == v;
            assert(map.dom().contains(key));
            assert(key.0 == obj);
            assert(completed.contains(map[key]));
            assert(key.1 == v);
            let task = map[key];
            assert(log_prefix_task_ids(log, executed_prefix_len).contains(task)) by {
                assert(completed_tasks_match_prefix(task_state, log, executed_prefix_len));
                assert(completed == log_prefix_task_ids(log, executed_prefix_len));
            }
            let i = choose|i: int| 0 <= i < executed_prefix_len && log[i].task_id == task;
            assert(0 <= i < log.len());
            assert(map_matches_log_prefix(map, log, executed_prefix_len));
            assert(map_keys_exact_for_txn(map, log[i]));
            assert(map.contains_key(key));
            assert(map[key] == task);
            assert(transaction_next_keys(log[i]).contains(key));
            lemma_transaction_next_keys_characterization(log[i], key);
            assert(txn_versions_well_formed(log[i])) by {
                assert(log_well_formed(log));
                assert(0 <= i < log.len());
            }
            assert(log[i].next_version.value > INITIAL_VERSION);
            assert(key.1 == log[i].next_version);
            assert(v == log[i].next_version);
            assert(v.value > INITIAL_VERSION);
        }

        lemma_seqnum_leq_total();
        assert(map.dom().finite());
        assert(versions.len() > 0);
        assert(committed_versions_for_object(map, completed, obj).finite()) by {
            assert(map.dom().finite());
            lemma_committed_versions_finite(map, completed, obj);
        }
        assert(versions == committed_versions_for_object(map, completed, obj));
        assert(versions.finite()) by {
            assert(versions == committed_versions_for_object(map, completed, obj));
            assert(committed_versions_for_object(map, completed, obj).finite());
        }
        let max_ver = max_committed_version_for_object(map, completed, obj);
        reveal(max_committed_version_for_object);
        assert(max_ver == versions.find_unique_maximal(|a: SeqNum, b: SeqNum| seqnum_leq(a, b)));
        versions.find_unique_maximal_ensures(|a: SeqNum, b: SeqNum| seqnum_leq(a, b));
        assert(vstd::relations::is_maximal(
            |a: SeqNum, b: SeqNum| seqnum_leq(a, b),
            max_ver,
            versions,
        ));
        assert(versions.contains(max_ver));
        assert(max_ver.value > INITIAL_VERSION) by {
            assert(versions.contains(max_ver));
        }

        assert(abstraction(dep_controller, task_state).object_versions[obj] == max_ver) by {
            reveal(abstraction);
            reveal(compute_committed_versions);
            broadcast use vstd::set::axiom_mk_map_index;
            broadcast use vstd::set::axiom_set_new;

            let pred = |o: ObjId| committed_versions_for_object(map, completed, o).len() > 0;
            assert(pred(obj)) by {
                assert(committed_versions_for_object(map, completed, obj).len() > 0);
            }
            vstd::set::axiom_set_new(pred, obj);
            assert(Set::new(pred).contains(obj));
        }
        assert(abstraction(dep_controller, task_state).object_versions[obj].value
            > INITIAL_VERSION);
    }
}

/// Helper: Get the maximum committed version for an object.
pub open spec fn max_committed_version_for_object(
    next_writer_map: Map<ObjKey, TaskId>,
    completed_tasks: Set<TaskId>,
    obj_id: ObjId,
) -> SeqNum
    recommends
        committed_versions_for_object(next_writer_map, completed_tasks, obj_id).finite(),
        committed_versions_for_object(next_writer_map, completed_tasks, obj_id).len() > 0,
        total_ordering(|a: SeqNum, b: SeqNum| seqnum_leq(a, b)),
{
    committed_versions_for_object(next_writer_map, completed_tasks, obj_id).find_unique_maximal(
        |a: SeqNum, b: SeqNum| seqnum_leq(a, b),
    )
}

// =============================================================================
// FORWARD SIMULATION
// =============================================================================
/// The key simulation property: a concurrent step corresponds to a sequential step.
///
/// When a task completes (via `complete_and_notify`), the abstraction changes
/// exactly as if we executed that transaction sequentially.
pub open spec fn step_corresponds(
    old_dep_controller: DependencyControllerSpec,
    new_dep_controller: DependencyControllerSpec,
    old_task_state: TaskState,
    new_task_state: TaskState,
    txn: Transaction,
) -> bool {
    // After the concurrent step, the abstraction matches sequential step
    abstraction(new_dep_controller, new_task_state) == sequential_step(
        abstraction(old_dep_controller, old_task_state),
        txn,
    )
}

/// Lemma: Complete_and_notify step simulates sequential_step.
///
/// This is the core forward simulation lemma.
pub proof fn lemma_concurrent_step_simulates_sequential(
    old_dep_controller: DependencyControllerSpec,
    new_dep_controller: DependencyControllerSpec,
    old_task_state: TaskState,
    new_task_state: TaskState,
    task_id: TaskId,
    txn: Transaction,
    next_keys: Set<ObjKey>,
)
    requires
// Transaction matches task

        txn.task_id == task_id,
        // Next-keys correspond to the transaction
        next_keys == transaction_next_keys(txn),
        // Concurrent precondition: task can complete
        old_task_state.can_complete_and_notify(task_id, next_keys),
        // Concurrent step: new_task_state is result of complete_and_notify
        new_task_state == old_task_state.complete_and_notify(task_id, next_keys),
        // Dependency controller state is preserved (next_keys already inserted)
        new_dep_controller.obj_task_map.contents == old_dep_controller.obj_task_map.contents,
        // Task has capabilities for next_keys (from get_prior_dependency_and_update)
        forall|key: ObjKey|
            next_keys.contains(key) ==> has_capability_for_key(
                old_dep_controller.obj_task_map.contents,
                task_id,
                key,
            ),
        // Map contains exactly this task's keys
        map_keys_exact_for_txn(old_dep_controller.obj_task_map.contents, txn),
        // Task's next_version is latest among completed versions for touched objects
        task_is_latest_for_objects(
            old_dep_controller.obj_task_map.contents,
            old_task_state.completed_tasks,
            txn.obj_versions,
            txn.next_version,
        ),
        // Finite domain for max over committed versions
        old_dep_controller.obj_task_map.contents.dom().finite(),
        total_ordering(|a: SeqNum, b: SeqNum| seqnum_leq(a, b)),
        // Ordering preserved before step
        old_task_state.ordering_preserved(),
    ensures
// Forward simulation: abstraction matches sequential step

        step_corresponds(
            old_dep_controller,
            new_dep_controller,
            old_task_state,
            new_task_state,
            txn,
        ),
{
    // Proof strategy:
    // 1) Show executed_tasks match (both insert task_id).
    // 2) Show object_versions maps match by extensionality:
    //    same domain and same value at each key.
    //
    // Assertion map (why the noisy assertions exist):
    // - Domain (contains_key): in write case, show committed set becomes non-empty;
    //   in non-write case, show committed set unchanged and sequential step preserves.
    // - Values: in write case, show max(committed ∪ {next}) == next_version (latest);
    //   in non-write case, show committed set unchanged and sequential value preserved.
    // - Finiteness/len: required to use max/choose lemmas on committed version sets.
    let old_abs = abstraction(old_dep_controller, old_task_state);
    let new_abs = abstraction(new_dep_controller, new_task_state);
    let seq_state = sequential_step(old_abs, txn);

    // Establish that the next-writer map contains exactly the txn's keys.
    // This follows from capabilities plus next_keys == transaction_next_keys(txn).
    assert(map_contains_transaction_keys(old_dep_controller.obj_task_map.contents, txn)) by {
        assert forall|key: ObjKey|
            transaction_next_keys(txn).contains(
                key,
            ) implies old_dep_controller.obj_task_map.contents.contains_key(key)
            && old_dep_controller.obj_task_map.contents[key] == txn.task_id by {
            assert(next_keys.contains(key));
            assert(has_capability_for_key(old_dep_controller.obj_task_map.contents, task_id, key));
        }
    }

    // Executed tasks match (abstraction copies completed_tasks; sequential_step inserts task_id).
    assert(new_abs.executed_tasks == new_task_state.completed_tasks);
    assert(seq_state.executed_tasks == old_abs.executed_tasks.insert(txn.task_id));
    assert(old_abs.executed_tasks == old_task_state.completed_tasks);
    assert(new_abs.executed_tasks == seq_state.executed_tasks);
    let new_completed = old_task_state.completed_tasks.insert(task_id);
    let map = old_dep_controller.obj_task_map.contents;
    let old_completed = old_task_state.completed_tasks;
    assert(new_task_state.completed_tasks == new_completed) by {
        assert(new_abs.executed_tasks == new_task_state.completed_tasks);
        assert(seq_state.executed_tasks == old_abs.executed_tasks.insert(txn.task_id));
        assert(old_abs.executed_tasks == old_task_state.completed_tasks);
        assert(new_abs.executed_tasks == seq_state.executed_tasks);
    }

    // Object versions match by extensionality: same domain and same values.
    assert(new_abs.object_versions =~= seq_state.object_versions) by {
        assert forall|obj: ObjId|
            new_abs.object_versions.contains_key(obj) <==> seq_state.object_versions.contains_key(
                obj,
            ) by {
            assert(map.dom().finite());
            if txn.writes_object(obj) {
                // Write case: sequential step introduces/updates obj; concurrent completion
                // inserts txn.next_version into committed set, making obj present in domain.
                lemma_sequential_step_writes_object(old_abs, txn, obj);
                assert(seq_state.object_versions.contains_key(obj));

                lemma_committed_versions_nonempty_after_complete_for_write(
                    map,
                    old_completed,
                    txn,
                    obj,
                );
                lemma_compute_committed_versions_domain(map, new_completed, obj);
                assert(new_task_state.completed_tasks == new_completed);
                assert(new_abs.object_versions.contains_key(obj));
            } else {
                // Non-write case: committed set for obj is unchanged, so domain membership
                // is preserved across the concurrent step.
                lemma_compute_committed_versions_preserves_nonwrite(map, old_completed, txn, obj);
                reveal(abstraction);
                assert(new_dep_controller.obj_task_map.contents == map);
                assert(new_task_state.completed_tasks == new_completed);
                assert(old_dep_controller.obj_task_map.contents == map);
                assert(old_task_state.completed_tasks == old_completed);
                assert(new_abs.object_versions.contains_key(obj) == compute_committed_versions(
                    map,
                    new_completed,
                ).contains_key(obj));
                assert(old_abs.object_versions.contains_key(obj) == compute_committed_versions(
                    map,
                    old_completed,
                ).contains_key(obj));
                assert(new_abs.object_versions.contains_key(obj)
                    <==> old_abs.object_versions.contains_key(obj)) by {
                    assert(compute_committed_versions(map, new_completed).contains_key(obj)
                        <==> compute_committed_versions(map, old_completed).contains_key(obj));
                }
                // Sequential step leaves unwritten objects unchanged.
                lemma_sequential_step_preserves_unwritten(old_abs, txn, obj);
                assert(seq_state.object_versions.contains_key(obj)
                    == old_abs.object_versions.contains_key(obj));
                assert(new_abs.object_versions.contains_key(obj)
                    <==> seq_state.object_versions.contains_key(obj));
            }
        }

        // Now show values match for every object in the domain.
        assert forall|obj: ObjId|
            new_abs.object_versions.contains_key(obj) implies new_abs.object_versions[obj]
            == seq_state.object_versions[obj] by {
            if txn.writes_object(obj) {
                // Write case: updated to txn.next_version on both sides.
                // "Latest" assumption makes txn.next_version the max committed version.
                lemma_sequential_step_writes_object(old_abs, txn, obj);
                lemma_committed_versions_max_after_complete_for_write(map, old_completed, txn, obj);

                // Unfold abstraction to connect new_abs.object_versions to committed versions.
                reveal(abstraction);
                assert(new_dep_controller.obj_task_map.contents == map);
                assert(new_task_state.completed_tasks == new_completed);
                lemma_compute_committed_versions_value(map, new_completed, obj);
                assert(new_abs.object_versions[obj] == max_committed_version_for_object(
                    map,
                    new_completed,
                    obj,
                ));
                assert(new_abs.object_versions[obj] == txn.next_version);
                assert(seq_state.object_versions[obj] == txn.next_version);
            } else {
                // Non-write case: committed set is unchanged, and sequential step preserves value.
                lemma_compute_committed_versions_preserves_nonwrite(map, old_completed, txn, obj);
                reveal(abstraction);
                assert(new_dep_controller.obj_task_map.contents == map);
                assert(new_task_state.completed_tasks == new_completed);
                assert(old_dep_controller.obj_task_map.contents == map);
                assert(old_task_state.completed_tasks == old_completed);

                assert(compute_committed_versions(map, new_completed).contains_key(obj)) by {
                    assert(new_abs.object_versions.contains_key(obj));
                }
                assert(compute_committed_versions(map, old_completed).contains_key(obj)) by {
                    assert(compute_committed_versions(map, new_completed).contains_key(obj));
                    assert(compute_committed_versions(map, new_completed).contains_key(obj)
                        <==> compute_committed_versions(map, old_completed).contains_key(obj));
                }

                assert(new_abs.object_versions[obj] == compute_committed_versions(
                    map,
                    new_completed,
                )[obj]);
                assert(old_abs.object_versions[obj] == compute_committed_versions(
                    map,
                    old_completed,
                )[obj]);
                assert(compute_committed_versions(map, new_completed)[obj]
                    == compute_committed_versions(map, old_completed)[obj]) by {
                    assert(compute_committed_versions(map, new_completed).contains_key(obj));
                }
                assert(new_abs.object_versions[obj] == old_abs.object_versions[obj]);

                assert(old_abs.object_versions.contains_key(obj)) by {
                    assert(new_abs.object_versions.contains_key(obj));
                    assert(new_abs.object_versions.contains_key(obj)
                        <==> old_abs.object_versions.contains_key(obj)) by {
                        assert(compute_committed_versions(map, new_completed).contains_key(obj)
                            <==> compute_committed_versions(map, old_completed).contains_key(obj));
                    }
                }
                lemma_sequential_step_preserves_unwritten(old_abs, txn, obj);
                assert(seq_state.object_versions[obj] == old_abs.object_versions[obj]);
            }
        }
    }

    // With matching domains and values, the abstract states are equal.
    assert(new_abs == seq_state);
}

// =============================================================================
// ABSTRACTION PROPERTIES
// =============================================================================
/// Lemma: Initial abstraction equals initial sequential state.
pub proof fn lemma_initial_abstraction()
    ensures
        abstraction(DependencyControllerSpec::init(), TaskState::init()) == ExecutionState::init(),
{
    // Goal: abstraction(DependencyControllerSpec::init(), TaskState::init()) == ExecutionState::init()
    //
    // By definition of abstraction:
    //   ExecutionState {
    //     object_versions: compute_committed_versions(init().obj_task_map.contents, init().completed_tasks),
    //     executed_tasks: init().completed_tasks,
    //   }
    //
    // We need:
    //   1. compute_committed_versions(Map::empty(), Set::empty()) == Map::empty()
    //   2. Set::empty() == Set::empty() (trivial)
    let init_dep = DependencyControllerSpec::init();
    let init_task = TaskState::init();
    let result = abstraction(init_dep, init_task);
    let expected = ExecutionState::init();

    assert(init_dep.obj_task_map.contents == Map::<ObjKey, TaskId>::empty());
    broadcast use vstd::map::axiom_map_empty;

    assert(init_dep.obj_task_map.contents.dom() == Set::<ObjKey>::empty());

    // compute_committed_versions produces Map::new(domain_pred, value_fn)
    // where domain_pred(obj) = exists|ver| ... && completed_tasks.contains(...)
    // With completed_tasks = Set::empty(), completed_tasks.contains(...) is always false
    // So domain_pred(obj) is always false
    // Therefore compute_committed_versions(...) has empty domain = Map::empty()

    // executed_tasks equality:
    assert(result.executed_tasks == init_task.completed_tasks);
    assert(expected.executed_tasks == Set::<TaskId>::empty());
    assert(init_task.completed_tasks == Set::<TaskId>::empty());

    // object_versions equality:
    // We need: compute_committed_versions(Map::empty(), Set::empty()) == Map::empty()
    //
    // compute_committed_versions produces Map::new(domain_pred, value_fn) where:
    //   domain_pred(obj) = exists|ver| map.contains_key((obj,ver)) && completed.contains(map[(obj,ver)])
    //
    // With map = Map::empty(): map.contains_key((obj,ver)) is always false
    // So domain_pred(obj) is false for all obj
    // Therefore the domain is empty, which equals Map::empty()

    // This requires Map extensionality: two maps are equal if they have same domain and values
    // Map::new with always-false domain predicate equals Map::empty()

    lemma_compute_committed_versions_empty(
        init_dep.obj_task_map.contents,
        init_task.completed_tasks,
    );

    assert forall|obj: ObjId| !expected.object_versions.contains_key(obj) by {
        // expected.object_versions == Map::empty()
    }

    // Both maps have empty domain, so they are equal
    assert(result.object_versions =~= expected.object_versions);

    // ExecutionState equality
    assert(result == expected);
}

/// Lemma: Abstraction preserves executed_tasks equality.
pub proof fn lemma_abstraction_executed_tasks(
    dep_controller: DependencyControllerSpec,
    task_state: TaskState,
)
    ensures
        abstraction(dep_controller, task_state).executed_tasks == task_state.completed_tasks,
{
    // Direct from definition of abstraction
}

/// Lemma: After a task completes, it appears in executed_tasks.
pub proof fn lemma_completed_task_in_abstraction(
    dep_controller: DependencyControllerSpec,
    old_task_state: TaskState,
    task_id: TaskId,
    next_keys: Set<ObjKey>,
)
    requires
        old_task_state.can_complete_and_notify(task_id, next_keys),
    ensures
        abstraction(
            dep_controller,
            old_task_state.complete_and_notify(task_id, next_keys),
        ).is_executed(task_id),
{
    // complete_and_notify adds task_id to completed_tasks
    // abstraction copies completed_tasks to executed_tasks
}

// =============================================================================
// REFINEMENT INVARIANT
// =============================================================================
/// Invariant: The concurrent system state refines to a prefix of sequential execution.
///
/// At any point, the abstraction of the concurrent state equals
/// sequential_execution(log[0..n]) for some n <= log.len()
pub open spec fn refinement_invariant(
    dep_controller: DependencyControllerSpec,
    task_state: TaskState,
    log: Seq<Transaction>,
    executed_prefix_len: int,
) -> bool {
    &&& 0 <= executed_prefix_len <= log.len()
    &&& completed_tasks_match_prefix(task_state, log, executed_prefix_len)
    &&& dep_controller.obj_task_map.contents.dom().finite()
    &&& map_matches_log_prefix(dep_controller.obj_task_map.contents, log, executed_prefix_len)
    &&& abstraction(dep_controller, task_state) == sequential_execution(
        log.take(executed_prefix_len as int),
    )
}

/// Lemma: Refinement invariant preserved by concurrent step that matches next log entry.
pub proof fn lemma_refinement_invariant_preserved(
    old_dep_controller: DependencyControllerSpec,
    new_dep_controller: DependencyControllerSpec,
    old_task_state: TaskState,
    new_task_state: TaskState,
    log: Seq<Transaction>,
    old_prefix_len: int,
    txn: Transaction,
    next_keys: Set<ObjKey>,
)
    requires
// Invariant held before

        refinement_invariant(old_dep_controller, old_task_state, log, old_prefix_len),
        log_well_formed(log),
        // Transaction is next in log
        0 <= old_prefix_len < log.len(),
        log[old_prefix_len] == txn,
        // Step preconditions
        old_task_state.can_complete_and_notify(txn.task_id, next_keys),
        new_task_state == old_task_state.complete_and_notify(txn.task_id, next_keys),
        new_dep_controller.obj_task_map.contents == old_dep_controller.obj_task_map.contents,
        // Next-keys correspond to the transaction
        next_keys == transaction_next_keys(txn),
        // Task has capabilities
        forall|key: ObjKey|
            next_keys.contains(key) ==> has_capability_for_key(
                old_dep_controller.obj_task_map.contents,
                txn.task_id,
                key,
            ),
        // Map contains exactly this task's keys
        map_keys_exact_for_txn(old_dep_controller.obj_task_map.contents, txn),
        old_task_state.ordering_preserved(),
    ensures
        refinement_invariant(new_dep_controller, new_task_state, log, old_prefix_len + 1),
{
    lemma_seqnum_leq_total();

    // Derive latest-version property from log order and prefix completion
    lemma_task_is_latest_from_log(
        old_dep_controller.obj_task_map.contents,
        old_task_state.completed_tasks,
        log,
        old_prefix_len,
        txn,
    );

    // Forward simulation for this step
    lemma_concurrent_step_simulates_sequential(
        old_dep_controller,
        new_dep_controller,
        old_task_state,
        new_task_state,
        txn.task_id,
        txn,
        next_keys,
    );

    // Completed tasks match the extended prefix
    lemma_log_prefix_task_ids_extend(log, old_prefix_len);
    assert(completed_tasks_match_prefix(new_task_state, log, old_prefix_len + 1)) by {
        assert(old_task_state.completed_tasks == log_prefix_task_ids(log, old_prefix_len));
        assert(new_task_state.completed_tasks == old_task_state.completed_tasks.insert(
            txn.task_id,
        ));
        assert(txn.task_id == log[old_prefix_len].task_id);
    }

    // Map matches the extended prefix (map is unchanged)
    assert(map_matches_log_prefix(
        new_dep_controller.obj_task_map.contents,
        log,
        old_prefix_len + 1,
    )) by {
        assert forall|i: int| 0 <= i < old_prefix_len + 1 implies map_contains_transaction_keys(
            new_dep_controller.obj_task_map.contents,
            log[i],
        ) && map_keys_exact_for_txn(new_dep_controller.obj_task_map.contents, log[i]) by {
            if i < old_prefix_len {
                assert(map_matches_log_prefix(
                    old_dep_controller.obj_task_map.contents,
                    log,
                    old_prefix_len,
                ));
                assert(map_contains_transaction_keys(
                    old_dep_controller.obj_task_map.contents,
                    log[i],
                ));
                assert(map_keys_exact_for_txn(old_dep_controller.obj_task_map.contents, log[i]));
            } else {
                assert(i == old_prefix_len);
                assert(map_contains_transaction_keys(old_dep_controller.obj_task_map.contents, txn))
                    by {
                    assert forall|key: ObjKey|
                        transaction_next_keys(txn).contains(
                            key,
                        ) implies old_dep_controller.obj_task_map.contents.contains_key(key)
                        && old_dep_controller.obj_task_map.contents[key] == txn.task_id by {
                        assert(next_keys.contains(key));
                        assert(has_capability_for_key(
                            old_dep_controller.obj_task_map.contents,
                            txn.task_id,
                            key,
                        ));
                    }
                }
                assert(map_keys_exact_for_txn(old_dep_controller.obj_task_map.contents, txn));
            }
        }
    }

    assert(new_dep_controller.obj_task_map.contents.dom().finite());

    // Abstraction matches sequential execution of extended prefix
    assert(abstraction(new_dep_controller, new_task_state) == sequential_execution(
        log.take((old_prefix_len + 1) as int),
    )) by {
        lemma_sequential_execution_take_step(log, old_prefix_len);
    }

    assert(refinement_invariant(new_dep_controller, new_task_state, log, old_prefix_len + 1));
}

} // verus!
