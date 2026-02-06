// Copyright (c) Mysten Labs, Inc.
// SPDX-License-Identifier: Apache-2.0
//! Tool-agnostic scheduling contract layer.
//!
//! This module captures the execution gate as a precondition contract
//! (`ready_to_execute`) and a tracked capability (`ExecutionPermit`).
//! Scheduler-specific strategies (notify/await, polling, channels) can prove
//! readiness in different ways while reusing the same execution contract.
use crate::sync::vdc_core::VerifiedVdcExec;
use crate::sync::vdc_sm;
use crate::types::*;
use vstd::map::Map;
use vstd::prelude::*;
use vstd::set::Set;

verus! {

/// Tool-agnostic readiness predicate over raw protocol maps.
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
pub open spec fn ready_to_execute_in_sync_state(s: vdc_sm::VdcSM::State, task_id: TaskId) -> bool {
    ready_to_execute_from_maps(s.notify_state, s.task_predecessors, task_id)
}

pub tracked struct ExecutionPermit {
    pub ghost task_id: TaskId,
    pub ghost prior_keys: Set<ObjKey>,
}

impl VerifiedVdcExec {
    /// Tool-agnostic execution gate:
    /// a task can run only when all predecessor keys are already signaled.
    pub open spec fn ready_to_execute(self, task_id: TaskId) -> bool {
        ready_to_execute_from_maps(
            self.notify_state_tok@.value(),
            self.task_predecessors_tok@.value(),
            task_id,
        )
    }

    /// Schedule-contract "prepare" step:
    /// register task dependencies before awaiting/satisfying them.
    pub proof fn schedule_prepare_step(tracked &mut self, task_id: TaskId, deps: Set<ObjKey>)
        requires
            old(self).token_coherent(),
            !old(self).task_predecessors_tok@.value().contains_key(task_id),
            forall|k: ObjKey|
                deps.contains(k) ==> old(self).notify_state_tok@.value().contains_key(k),
        ensures
            self.token_coherent(),
            self.task_predecessors_tok@.value() == old(self).task_predecessors_tok@.value().insert(
                task_id,
                deps,
            ),
            self.task_predecessors_tok@.value().contains_key(task_id),
            self.task_predecessors_tok@.value()[task_id] == deps,
            self.notify_state_tok@.value() == old(self).notify_state_tok@.value(),
            self.completed_tasks_tok@.value() == old(self).completed_tasks_tok@.value(),
    {
        self.register_task_deps_step(task_id, deps);
    }

    /// Acquire an execution permit once readiness has been established.
    pub proof fn acquire_execution_permit(tracked &mut self, task_id: TaskId) -> (tracked permit:
        ExecutionPermit)
        requires
            old(self).token_coherent(),
            old(self).ready_to_execute(task_id),
        ensures
            self.token_coherent(),
            self.next_writer_tok@.value() == old(self).next_writer_tok@.value(),
            self.notify_state_tok@.value() == old(self).notify_state_tok@.value(),
            self.task_predecessors_tok@.value() == old(self).task_predecessors_tok@.value(),
            self.completed_tasks_tok@.value() == old(self).completed_tasks_tok@.value(),
            permit.task_id == task_id,
            permit.prior_keys == old(self).task_predecessors_tok@.value()[task_id],
            forall|k: ObjKey|
                permit.prior_keys.contains(k) ==> old(self).notify_state_tok@.value().contains_key(
                    k,
                ) && old(self).notify_state_tok@.value()[k] == NotifyState::Signaled,
    {
        let ghost prior = self.task_predecessors_tok@.value()[task_id];
        assert forall|k: ObjKey|
            prior.contains(k) implies self.notify_state_tok@.value().contains_key(k)
            && self.notify_state_tok@.value()[k] == NotifyState::Signaled by {
            assert(self.ready_to_execute(task_id));
        }
        ExecutionPermit { task_id: task_id, prior_keys: prior }
    }

    /// Schedule-contract execution step:
    /// business execution is guarded by `ExecutionPermit`, then completion/signal
    /// is discharged through the existing verified transition wrapper.
    pub proof fn schedule_exec_step(
        tracked &mut self,
        task_id: TaskId,
        next_keys: Set<ObjKey>,
        tracked permit: ExecutionPermit,
    )
        requires
            old(self).token_coherent(),
            old(self).task_predecessors_tok@.value().contains_key(task_id),
            permit.task_id == task_id,
            permit.prior_keys == old(self).task_predecessors_tok@.value()[task_id],
            forall|k: ObjKey|
                permit.prior_keys.contains(k) ==> old(self).notify_state_tok@.value().contains_key(
                    k,
                ) && old(self).notify_state_tok@.value()[k] == NotifyState::Signaled,
            forall|k: ObjKey|
                next_keys.contains(k) ==> old(self).notify_state_tok@.value().contains_key(k),
        ensures
            self.token_coherent(),
            self.task_predecessors_tok@.value() == old(self).task_predecessors_tok@.value(),
            self.completed_tasks_tok@.value() == old(self).completed_tasks_tok@.value().insert(
                task_id,
            ),
            self.completed_tasks_tok@.value().contains(task_id),
            forall|k: ObjKey|
                next_keys.contains(k) ==> self.notify_state_tok@.value().contains_key(k)
                    && self.notify_state_tok@.value()[k] == NotifyState::Signaled,
    {
        assert forall|k: ObjKey|
            old(self).task_predecessors_tok@.value()[task_id].contains(k) implies old(
            self,
        ).notify_state_tok@.value().contains_key(k) && old(self).notify_state_tok@.value()[k]
            == NotifyState::Signaled by {
            assert(permit.prior_keys == old(self).task_predecessors_tok@.value()[task_id]);
            assert(permit.prior_keys.contains(k));
        }
        self.complete_and_signal_step(task_id, next_keys);
    }

    /// High-level contract API:
    /// execute (under readiness) and finalize signaling in one verified step.
    pub proof fn schedule_exec_when_ready_step(
        tracked &mut self,
        task_id: TaskId,
        next_keys: Set<ObjKey>,
    )
        requires
            old(self).token_coherent(),
            old(self).ready_to_execute(task_id),
            forall|k: ObjKey|
                next_keys.contains(k) ==> old(self).notify_state_tok@.value().contains_key(k),
        ensures
            self.token_coherent(),
            self.task_predecessors_tok@.value() == old(self).task_predecessors_tok@.value(),
            self.completed_tasks_tok@.value() == old(self).completed_tasks_tok@.value().insert(
                task_id,
            ),
            self.completed_tasks_tok@.value().contains(task_id),
            forall|k: ObjKey|
                next_keys.contains(k) ==> self.notify_state_tok@.value().contains_key(k)
                    && self.notify_state_tok@.value()[k] == NotifyState::Signaled,
    {
        let tracked permit = self.acquire_execution_permit(task_id);
        self.schedule_exec_step(task_id, next_keys, permit);
    }
}

} // verus!
