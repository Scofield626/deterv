// Copyright (c) Mysten Labs, Inc.
// SPDX-License-Identifier: Apache-2.0
//! Notify/await-specific readiness lemmas.
//!
//! These lemmas model one concrete scheduling strategy:
//! await each predecessor notify handle, then execute.
//! They discharge the tool-agnostic readiness contract in
//! `sync/schedule_contract.rs`.
use crate::sync::schedule_contract;
use crate::sync::vdc_sm;
use crate::types::*;
use vstd::map::Map;
use vstd::prelude::*;
use vstd::set::Set;

verus! {

/// If await observed every predecessor key as Signaled, the generic execution
/// readiness predicate holds for those protocol maps.
pub proof fn lemma_notify_await_establishes_ready_from_maps(
    notify_state: Map<ObjKey, NotifyState>,
    task_predecessors: Map<TaskId, Set<ObjKey>>,
    task_id: TaskId,
    awaited_keys: Set<ObjKey>,
)
    requires
        task_predecessors.contains_key(task_id),
        awaited_keys == task_predecessors[task_id],
        forall|k: ObjKey|
            awaited_keys.contains(k) ==> notify_state.contains_key(k) && notify_state[k]
                == NotifyState::Signaled,
    ensures
        schedule_contract::ready_to_execute_from_maps(notify_state, task_predecessors, task_id),
{
    assert(task_predecessors.contains_key(task_id));
    assert forall|k: ObjKey|
        task_predecessors[task_id].contains(k) implies notify_state.contains_key(k)
        && notify_state[k] == NotifyState::Signaled by {
        assert(awaited_keys == task_predecessors[task_id]);
        assert(awaited_keys.contains(k));
    }
}

/// Same readiness fact in terms of the sync state-machine state.
pub proof fn lemma_notify_await_establishes_ready_in_sync_state(
    s: vdc_sm::VdcSM::State,
    task_id: TaskId,
    awaited_keys: Set<ObjKey>,
)
    requires
        s.task_predecessors.contains_key(task_id),
        awaited_keys == s.task_predecessors[task_id],
        forall|k: ObjKey|
            awaited_keys.contains(k) ==> s.notify_state.contains_key(k) && s.notify_state[k]
                == NotifyState::Signaled,
    ensures
        schedule_contract::ready_to_execute_in_sync_state(s, task_id),
{
    lemma_notify_await_establishes_ready_from_maps(
        s.notify_state,
        s.task_predecessors,
        task_id,
        awaited_keys,
    );
}

} // verus!
