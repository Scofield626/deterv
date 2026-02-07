// Copyright (c) Mysten Labs, Inc.
// SPDX-License-Identifier: Apache-2.0
//! VerusSync state machine for dependency protocol scaffolding.
//!
//! This starts with a minimal transition system and will be refined into the
//! full `get_prior_dependency_and_update` protocol.
use crate::types::*;
use verus_state_machines_macros::tokenized_state_machine;
use vstd::map::Map;
use vstd::prelude::*;
use vstd::set::Set;
use vstd::state_machine_internal::*;

verus! {

tokenized_state_machine!(
    VdcSM {
        fields {
            #[sharding(constant)]
            pub initial_version: SeqNum,

            #[sharding(variable)]
            pub next_writer: Map<ObjKey, TaskId>,

            #[sharding(variable)]
            pub notify_state: Map<ObjKey, NotifyState>,

            #[sharding(variable)]
            pub task_predecessors: Map<TaskId, Set<ObjKey>>,

            #[sharding(variable)]
            pub completed_tasks: Set<TaskId>,
        }

        init!{
            initialize(init_ver: SeqNum) {
                init initial_version = init_ver;
                init next_writer = Map::empty();
                init notify_state = Map::empty();
                init task_predecessors = Map::empty();
                init completed_tasks = Set::empty();
            }
        }

        transition!{
            register_next_key(task_id: TaskId, key: ObjKey) {
                if pre.next_writer.contains_key(key) {
                    update next_writer = pre.next_writer;
                } else {
                    update next_writer = pre.next_writer.insert(key, task_id);
                    update notify_state = pre.notify_state.insert(key, NotifyState::Pending);
                }
            }
        }

        transition!{
            register_task_deps(task_id: TaskId, deps: Set<ObjKey>) {
                require(!pre.task_predecessors.contains_key(task_id));
                require(forall|k: ObjKey| deps.contains(k) ==> pre.notify_state.contains_key(k));
                update task_predecessors = pre.task_predecessors.insert(task_id, deps);
            }
        }

        transition!{
            complete_and_signal(task_id: TaskId, next_keys: Set<ObjKey>) {
                require(pre.task_predecessors.contains_key(task_id));

                let prior_keys = pre.task_predecessors.index(task_id);
                require(forall|k: ObjKey|
                    prior_keys.contains(k) ==> pre.notify_state.contains_key(k)
                        && pre.notify_state.index(k) == NotifyState::Signaled);
                require(forall|k: ObjKey| next_keys.contains(k) ==> pre.notify_state.contains_key(k));

                let signaled = Map::new(
                    |k: ObjKey| next_keys.contains(k),
                    |k: ObjKey| NotifyState::Signaled,
                );

                update notify_state = pre.notify_state.union_prefer_right(signaled);
                update completed_tasks = pre.completed_tasks.insert(task_id);
            }
        }
    }
);

/// Ordering invariant used by bridge/harness modules.
pub open spec fn ordering_preserved(s: VdcSM::State) -> bool {
    forall|task_id: TaskId|
        s.completed_tasks.contains(task_id) ==> {
            s.task_predecessors.contains_key(task_id) && {
                let prior = s.task_predecessors.index(task_id);
                forall|k: ObjKey|
                    prior.contains(k) ==> s.notify_state.contains_key(k) && s.notify_state.index(k)
                        == NotifyState::Signaled
            }
        }
}

/// Monotonic-map relation mirroring `entry_or_insert` immutability semantics.
pub open spec fn next_writer_extends(old: VdcSM::State, new: VdcSM::State) -> bool {
    forall|k: ObjKey|
        old.next_writer.contains_key(k) ==> new.next_writer.contains_key(k)
            && new.next_writer.index(k) == old.next_writer.index(k)
}

/// Tool-agnostic readiness predicate over raw protocol maps.
///
/// A task is ready to execute when all its predecessor keys are signaled.
pub open spec fn ready_to_execute_from_maps(
    notify_state: Map<ObjKey, NotifyState>,
    task_predecessors: Map<TaskId, Set<ObjKey>>,
    task_id: TaskId,
) -> bool {
    &&& task_predecessors.contains_key(task_id)
    &&& {
        let prior = task_predecessors[task_id];
        forall|k: ObjKey|
            prior.contains(k) ==> notify_state.contains_key(k) && notify_state[k]
                == NotifyState::Signaled
    }
}

/// Same readiness predicate projected from the sync state machine state.
pub open spec fn ready_to_execute_in_sync_state(s: VdcSM::State, task_id: TaskId) -> bool {
    ready_to_execute_from_maps(s.notify_state, s.task_predecessors, task_id)
}

} // verus!
