// Copyright (c) Mysten Labs, Inc.
// SPDX-License-Identifier: Apache-2.0
//! Abstraction and Per-Object Refinement Support (Phase 2)
//!
//! This module defines the abstraction from concurrent state to sequential state
//! and proves supporting lemmas used by the final-state determinism proof.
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
//! 2. Prove per-object properties about committed versions and max version
//! 3. Use next-writer capabilities to show version correspondence
use super::concurrent_map::ConcurrentMapSpec;
use super::get_prior_deps::DependencyControllerSpec;
use super::next_writer::{has_capability_for_key, next_writer_monotone};
use super::sequential_model::{
    log_task_ids, log_well_formed, txn_versions_well_formed, ExecutionState, Transaction,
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

/// Abstraction produces a well-formed execution state under log/map consistency.
pub proof fn lemma_abstraction_well_formed_from_log(
    dep_controller: DependencyControllerSpec,
    task_state: TaskState,
    log: Seq<Transaction>,
)
    requires
        log_well_formed(log),
        task_state.completed_tasks == log_task_ids(log),
        map_matches_log_prefix(dep_controller.obj_task_map.contents, log, log.len() as int),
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
            // completed_tasks equals log_task_ids(log), so task appears in the log.
            assert(log_task_ids(log).contains(task)) by {
                assert(completed == log_task_ids(log));
            }
            let pred = |tid: TaskId| exists|i: int| 0 <= i < log.len() && log[i].task_id == tid;
            vstd::set::axiom_set_new(pred, task);
            assert(pred(task));
            let i = choose|i: int| 0 <= i < log.len() && log[i].task_id == task;
            assert(map_matches_log_prefix(map, log, log.len() as int));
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

} // verus!
