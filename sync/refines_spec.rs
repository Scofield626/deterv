// Copyright (c) Mysten Labs, Inc.
// SPDX-License-Identifier: Apache-2.0
//! Refinement bridge skeleton from VerusSync state to existing spec models.
use crate::concurrent_map::ConcurrentMapSpec;
use crate::get_prior_deps::DependencyControllerSpec;
use crate::lifting;
use crate::next_writer;
use crate::refinement;
use crate::sequential_model;
use crate::sync::schedule_contract;
use crate::sync::vdc_sm;
use crate::task_ordering::{self, TaskState};
use crate::types::*;
use vstd::map::Map;
use vstd::prelude::*;
use vstd::seq::Seq;
use vstd::set::Set;

verus! {

pub open spec fn abs_dep_controller(s: vdc_sm::VdcSM::State) -> DependencyControllerSpec {
    DependencyControllerSpec {
        obj_task_map: ConcurrentMapSpec { contents: s.next_writer },
        initial_version: s.initial_version,
    }
}

pub open spec fn abs_task_state(s: vdc_sm::VdcSM::State) -> TaskState {
    TaskState {
        notify_states: s.notify_state,
        completed_tasks: s.completed_tasks,
        task_predecessors: s.task_predecessors,
    }
}

/// Abstract dependency-controller state after the `register_next_key` transition.
pub open spec fn dep_after_register_next_key(
    s: vdc_sm::VdcSM::State,
    task_id: TaskId,
    key: ObjKey,
) -> DependencyControllerSpec {
    if s.next_writer.contains_key(key) {
        abs_dep_controller(s)
    } else {
        DependencyControllerSpec {
            obj_task_map: ConcurrentMapSpec { contents: s.next_writer.insert(key, task_id) },
            initial_version: s.initial_version,
        }
    }
}

/// Abstract task-ordering state after the `register_next_key` transition.
pub open spec fn task_after_register_next_key(s: vdc_sm::VdcSM::State, key: ObjKey) -> TaskState {
    if s.next_writer.contains_key(key) {
        abs_task_state(s)
    } else {
        TaskState {
            notify_states: s.notify_state.insert(key, NotifyState::Pending),
            completed_tasks: s.completed_tasks,
            task_predecessors: s.task_predecessors,
        }
    }
}

/// Abstract task-ordering state after the `register_task_deps` transition.
pub open spec fn task_after_register_task_deps(
    s: vdc_sm::VdcSM::State,
    task_id: TaskId,
    deps: Set<ObjKey>,
) -> TaskState {
    TaskState {
        notify_states: s.notify_state,
        completed_tasks: s.completed_tasks,
        task_predecessors: s.task_predecessors.insert(task_id, deps),
    }
}

/// Abstract task-ordering state after the `complete_and_signal` transition.
pub open spec fn task_after_complete_and_signal(
    s: vdc_sm::VdcSM::State,
    task_id: TaskId,
    next_keys: Set<ObjKey>,
) -> TaskState {
    let signaled = Map::new(|k: ObjKey| next_keys.contains(k), |k: ObjKey| NotifyState::Signaled);
    TaskState {
        notify_states: s.notify_state.union_prefer_right(signaled),
        completed_tasks: s.completed_tasks.insert(task_id),
        task_predecessors: s.task_predecessors,
    }
}

/// `register_next_key` map effect matches
/// `DependencyControllerSpec::entry_helper_spec`.
pub proof fn lemma_dep_after_register_next_key_refines_entry_helper(
    s: vdc_sm::VdcSM::State,
    task_id: TaskId,
    key: ObjKey,
)
    ensures
        dep_after_register_next_key(s, task_id, key).obj_task_map.contents == abs_dep_controller(
            s,
        ).entry_helper_spec(key.0, key.1, task_id).0.obj_task_map.contents,
        dep_after_register_next_key(s, task_id, key).initial_version == abs_dep_controller(
            s,
        ).entry_helper_spec(key.0, key.1, task_id).0.initial_version,
{
    let dep = abs_dep_controller(s);
    let dep_after_entry = dep.entry_helper_spec(key.0, key.1, task_id).0;
    if s.next_writer.contains_key(key) {
        assert(dep.obj_task_map.contents.contains_key(key));
        assert(dep.obj_task_map.entry_or_insert(key, task_id).0 == dep.obj_task_map);
        assert(dep_after_entry == dep);
    } else {
        assert(!dep.obj_task_map.contents.contains_key(key));
        assert(dep.obj_task_map.entry_or_insert(key, task_id).0 == dep.obj_task_map.insert(
            key,
            task_id,
        ));
        assert(dep_after_entry.obj_task_map == dep.obj_task_map.insert(key, task_id));
        assert(dep_after_entry.initial_version == dep.initial_version);
    }
}

/// `register_next_key` notify effect aligns with task spec
/// transition shape (insert Pending only on first registration).
pub proof fn lemma_task_after_register_next_key_refines_task_transition(
    s: vdc_sm::VdcSM::State,
    key: ObjKey,
)
    ensures
        s.next_writer.contains_key(key) ==> task_after_register_next_key(s, key) == abs_task_state(
            s,
        ),
        !s.next_writer.contains_key(key) ==> task_after_register_next_key(s, key) == abs_task_state(
            s,
        ).register_notify(key),
{
    if s.next_writer.contains_key(key) {
    } else {
        assert(task_after_register_next_key(s, key).notify_states == s.notify_state.insert(
            key,
            NotifyState::Pending,
        ));
        assert(abs_task_state(s).register_notify(key).notify_states == s.notify_state.insert(
            key,
            NotifyState::Pending,
        ));
    }
}

/// `register_task_deps` transition corresponds directly to
/// `TaskState::register_task_deps`.
pub proof fn lemma_task_after_register_task_deps_refines_task_transition(
    s: vdc_sm::VdcSM::State,
    task_id: TaskId,
    deps: Set<ObjKey>,
)
    ensures
        task_after_register_task_deps(s, task_id, deps) == abs_task_state(s).register_task_deps(
            task_id,
            deps,
        ),
{
}

/// `complete_and_signal` transition corresponds directly to
/// `TaskState::complete_and_notify`.
pub proof fn lemma_task_after_complete_and_signal_refines_task_transition(
    s: vdc_sm::VdcSM::State,
    task_id: TaskId,
    next_keys: Set<ObjKey>,
)
    ensures
        task_after_complete_and_signal(s, task_id, next_keys) == abs_task_state(
            s,
        ).complete_and_notify(task_id, next_keys),
{
}

/// `register_next_key` preserves the next-writer monotonicity relation used by
/// the existing refinement lemmas.
pub proof fn lemma_dep_after_register_next_key_monotone(
    s: vdc_sm::VdcSM::State,
    task_id: TaskId,
    key: ObjKey,
)
    ensures
        next_writer::next_writer_monotone(
            abs_dep_controller(s).obj_task_map.contents,
            dep_after_register_next_key(s, task_id, key).obj_task_map.contents,
        ),
{
    let old_map = abs_dep_controller(s).obj_task_map.contents;
    let new_map = dep_after_register_next_key(s, task_id, key).obj_task_map.contents;
    if s.next_writer.contains_key(key) {
        assert(new_map == old_map);
    } else {
        assert(old_map == s.next_writer);
        assert(new_map == s.next_writer.insert(key, task_id));
    }

    assert forall|k: ObjKey| #[trigger] old_map.contains_key(k) implies new_map.contains_key(k)
        && new_map[k] == old_map[k] by {
        if s.next_writer.contains_key(key) {
            assert(new_map == old_map);
        } else {
            assert(old_map == s.next_writer);
            assert(new_map == s.next_writer.insert(key, task_id));
            assert(s.next_writer.contains_key(k));
            assert(s.next_writer.insert(key, task_id).contains_key(k));
            assert(s.next_writer.insert(key, task_id)[k] == s.next_writer[k]);
        }
    }
}

/// Sync preconditions for `register_task_deps` imply the corresponding
/// `TaskState` precondition.
pub proof fn lemma_sync_register_task_deps_pre_refines_task_pre(
    s: vdc_sm::VdcSM::State,
    task_id: TaskId,
    deps: Set<ObjKey>,
)
    requires
        !s.task_predecessors.contains_key(task_id),
        forall|k: ObjKey| deps.contains(k) ==> s.notify_state.contains_key(k),
    ensures
        abs_task_state(s).can_register_task_deps(task_id, deps),
{
    assert(!abs_task_state(s).task_predecessors.contains_key(task_id));
    assert forall|k: ObjKey| deps.contains(k) implies abs_task_state(s).notify_states.contains_key(
        k,
    ) by {
        assert(s.notify_state.contains_key(k));
    }
}

/// Sync preconditions for `complete_and_signal` imply the corresponding
/// `TaskState` precondition.
pub proof fn lemma_sync_complete_and_signal_pre_refines_task_pre(
    s: vdc_sm::VdcSM::State,
    task_id: TaskId,
    next_keys: Set<ObjKey>,
)
    requires
        s.task_predecessors.contains_key(task_id),
        forall|k: ObjKey|
            s.task_predecessors.index(task_id).contains(k) ==> s.notify_state.contains_key(k)
                && s.notify_state.index(k) == NotifyState::Signaled,
        forall|k: ObjKey| next_keys.contains(k) ==> s.notify_state.contains_key(k),
    ensures
        abs_task_state(s).can_complete_and_notify(task_id, next_keys),
{
    assert(abs_task_state(s).task_predecessors.contains_key(task_id));
    assert forall|k: ObjKey|
        abs_task_state(s).task_predecessors.index(task_id).contains(k) implies abs_task_state(
        s,
    ).notify_states.contains_key(k) && abs_task_state(s).notify_states[k]
        == NotifyState::Signaled by {
        assert(s.task_predecessors.index(task_id).contains(k));
        assert(s.notify_state.contains_key(k));
        assert(s.notify_state.index(k) == NotifyState::Signaled);
    }
    assert(abs_task_state(s).can_await_prior_deps(task_id));
    assert forall|k: ObjKey| next_keys.contains(k) implies abs_task_state(
        s,
    ).notify_states.contains_key(k) by {
        assert(s.notify_state.contains_key(k));
    }
}

/// Contract boundary bridge:
/// tool-agnostic `ready_to_execute` precondition implies the task-ordering
/// precondition for completion.
pub proof fn lemma_ready_contract_pre_refines_task_pre(
    s: vdc_sm::VdcSM::State,
    task_id: TaskId,
    next_keys: Set<ObjKey>,
)
    requires
        schedule_contract::ready_to_execute_in_sync_state(s, task_id),
        forall|k: ObjKey| next_keys.contains(k) ==> s.notify_state.contains_key(k),
    ensures
        abs_task_state(s).can_complete_and_notify(task_id, next_keys),
{
    assert(s.task_predecessors.contains_key(task_id));
    assert forall|k: ObjKey|
        s.task_predecessors.index(task_id).contains(k) implies s.notify_state.contains_key(k)
        && s.notify_state.index(k) == NotifyState::Signaled by {
        assert(schedule_contract::ready_to_execute_in_sync_state(s, task_id));
    }
    lemma_sync_complete_and_signal_pre_refines_task_pre(s, task_id, next_keys);
}

/// Ordering-preservation bridge for the sync `complete_and_signal` shape.
pub proof fn lemma_task_after_complete_and_signal_preserves_ordering_from_sync(
    s: vdc_sm::VdcSM::State,
    task_id: TaskId,
    next_keys: Set<ObjKey>,
)
    requires
        vdc_sm::ordering_preserved(s),
        s.task_predecessors.contains_key(task_id),
        forall|k: ObjKey|
            s.task_predecessors.index(task_id).contains(k) ==> s.notify_state.contains_key(k)
                && s.notify_state.index(k) == NotifyState::Signaled,
        forall|k: ObjKey| next_keys.contains(k) ==> s.notify_state.contains_key(k),
    ensures
        task_after_complete_and_signal(s, task_id, next_keys).ordering_preserved(),
{
    lemma_abs_task_state_ordering_from_sync(s);
    lemma_sync_complete_and_signal_pre_refines_task_pre(s, task_id, next_keys);
    task_ordering::lemma_complete_and_notify_preserves_ordering(
        abs_task_state(s),
        task_id,
        next_keys,
    );
    lemma_task_after_complete_and_signal_refines_task_transition(s, task_id, next_keys);
}

/// Completion bridge:
/// reuses the existing refinement/lifting theorem path from a sync
/// state abstraction.
pub proof fn lemma_sync_state_reuses_existing_refinement_path(
    s: vdc_sm::VdcSM::State,
    log: Seq<sequential_model::Transaction>,
)
    requires
        sequential_model::log_well_formed(log),
        vdc_sm::ordering_preserved(s),
        abs_task_state(s).completed_tasks == sequential_model::log_task_ids(log),
        refinement::map_matches_log_prefix(
            abs_dep_controller(s).obj_task_map.contents,
            log,
            log.len() as int,
        ),
        abs_dep_controller(s).obj_task_map.contents.dom().finite(),
        lifting::all_per_object_properties_hold(abs_dep_controller(s), abs_task_state(s), log),
    ensures
        refinement::abstraction(abs_dep_controller(s), abs_task_state(s))
            == sequential_model::sequential_execution(log),
{
    lemma_abs_task_state_ordering_from_sync(s);
    lifting::lemma_per_object_properties_lift_to_refinement(
        abs_dep_controller(s),
        abs_task_state(s),
        log,
    );
}

/// Bridge lemma: sync ordering predicate implies the existing
/// task-ordering invariant after abstraction.
pub proof fn lemma_abs_task_state_ordering_from_sync(s: vdc_sm::VdcSM::State)
    requires
        vdc_sm::ordering_preserved(s),
    ensures
        abs_task_state(s).ordering_preserved(),
{
    assert forall|task_id: TaskId| abs_task_state(s).completed_tasks.contains(task_id) implies {
        abs_task_state(s).task_predecessors.contains_key(task_id) && {
            let prior = abs_task_state(s).task_predecessors[task_id];
            forall|k: ObjKey|
                prior.contains(k) ==> abs_task_state(s).notify_states.contains_key(k)
                    && abs_task_state(s).notify_states[k] == NotifyState::Signaled
        }
    } by {
        assert(s.completed_tasks.contains(task_id));
        assert(vdc_sm::ordering_preserved(s));
        assert(s.task_predecessors.contains_key(task_id));
        let prior_sync = s.task_predecessors.index(task_id);
        assert(abs_task_state(s).task_predecessors[task_id] == prior_sync);

        assert forall|k: ObjKey|
            abs_task_state(s).task_predecessors[task_id].contains(k) implies abs_task_state(
            s,
        ).notify_states.contains_key(k) && abs_task_state(s).notify_states[k]
            == NotifyState::Signaled by {
            assert(prior_sync.contains(k));
            assert(s.notify_state.contains_key(k));
            assert(s.notify_state.index(k) == NotifyState::Signaled);
            assert(abs_task_state(s).notify_states[k] == NotifyState::Signaled);
        }
    }
}

} // verus!
