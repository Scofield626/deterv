// Copyright (c) Mysten Labs, Inc.
// SPDX-License-Identifier: Apache-2.0
//! Task lifecycle using a thread pool with synchronous primitives.
//!
//! `spawn_task_sync` replaces `runtime::spawn_task` with a pool-based
//! implementation using synchronous primitives that lives entirely in the
//! Verus world.
use std::result::Result;
use std::sync::Arc;
use std::vec::Vec;

use super::pool::{PoolHandle, SyncPool};
use super::signal::{
    notify_successors_for_signal_batch, notify_successors_untyped, wait_on_prior_handles,
    wait_on_prior_handles_untyped, SyncNotify,
};
use super::vdc::{
    lemma_next_slots_match_signal_batch, lemma_prior_slots_match_wait_batch,
    obj_versions_match_registered_view, obj_versions_write_set,
    register_task_model_from_registered_view_with_witnesses,
    registered_view_after_sync_rt_registration, signal_batch_from_registration,
    signal_obligations_match_permit, signal_slots_match_batch, unique_obj_ids,
    wait_batch_from_registration, wait_slots_match_batch, wait_witnesses_match_permit,
    SyncRtExecHandleBundle, SyncRtRegistrationWitness, SyncRtSignalWitnessBatch,
    SyncRtWaitWitnessBatch, SyncVdc, SyncVdcState,
};
use crate::framework::ghost_state::DepState;
use crate::framework::types::*;
use crate::sync::pessimistic::dep_controller::{controller_inv, DepController};
use vstd::prelude::*;

verus! {

#[verifier::external_body]
fn invoke_task_body<F: FnOnce() -> T + Send + 'static, T: Send + 'static>(body: F) -> (value: T) {
    body()
}

fn run_registered_task<F: FnOnce() -> T + Send + 'static, T: Send + 'static>(
    vdc: Arc<SyncVdc>,
    obj_versions: Vec<(ObjId, SeqNum)>,
    exec_bundle: SyncRtExecHandleBundle,
    body: F,
) -> (value: T)
    requires
        vdc.well_formed(),
        exec_bundle.prior_handles.len() == exec_bundle.prior_slots.len(),
        exec_bundle.next_handles.len() == exec_bundle.next_slots.len(),
        forall|i: int|
            0 <= i < exec_bundle.prior_handles.len() ==> exec_bundle.prior_handles[i].slot()
                == exec_bundle.prior_slots[i],
        forall|i: int|
            0 <= i < exec_bundle.next_handles.len() ==> exec_bundle.next_handles[i].slot()
                == exec_bundle.next_slots[i],
{
    let SyncRtExecHandleBundle { prior_slots: _, next_slots: _, prior_handles, next_handles } =
        exec_bundle;
    wait_on_prior_handles_untyped(&prior_handles);

    vdc.remove_prior(&obj_versions);

    let value = invoke_task_body(body);

    notify_successors_untyped(&next_handles);
    value
}

fn run_registered_task_with_witnesses<F: FnOnce() -> T + Send + 'static, T: Send + 'static>(
    vdc: Arc<SyncVdc>,
    obj_versions: Vec<(ObjId, SeqNum)>,
    exec_bundle: SyncRtExecHandleBundle,
    Tracked(wait_batch): Tracked<SyncRtWaitWitnessBatch>,
    Tracked(signal_batch): Tracked<SyncRtSignalWitnessBatch>,
    body: F,
) -> (value: T)
    requires
        vdc.well_formed(),
        exec_bundle.prior_handles.len() == exec_bundle.prior_slots.len(),
        exec_bundle.next_handles.len() == exec_bundle.next_slots.len(),
        forall|i: int|
            0 <= i < exec_bundle.prior_handles.len() ==> exec_bundle.prior_handles[i].slot()
                == exec_bundle.prior_slots[i],
        forall|i: int|
            0 <= i < exec_bundle.next_handles.len() ==> exec_bundle.next_handles[i].slot()
                == exec_bundle.next_slots[i],
        wait_slots_match_batch(exec_bundle.prior_slots@, wait_batch.wait_witnesses),
        signal_slots_match_batch(exec_bundle.next_slots@, signal_batch.signal_obligations),
{
    let SyncRtExecHandleBundle { prior_slots, next_slots, prior_handles, next_handles } =
        exec_bundle;
    let Tracked(_signaled_batch) = wait_on_prior_handles(
        &prior_slots,
        &prior_handles,
        Tracked(wait_batch),
    );

    vdc.remove_prior(&obj_versions);

    let value = invoke_task_body(body);

    notify_successors_for_signal_batch(&next_slots, &next_handles, Tracked(signal_batch));
    value
}

// =============================================================================
// spawn_task_sync
// =============================================================================
/// Pool handle paired with the proof-side registration witness used to justify
/// the submitted task's dependency and successor slots.
#[verifier::reject_recursive_types(T)]
pub struct SpawnedTask<T> {
    pub handle: PoolHandle<T>,
    pub registration: Tracked<SyncRtRegistrationWitness>,
}

impl<T> SpawnedTask<T> {
    pub fn join(self) -> (result: Result<T, String>) {
        let SpawnedTask { handle, registration: Tracked(_registration) } = self;
        handle.join()
    }
}

/// Spawn a task while updating the tracked `SyncVdcState` token for the
/// registration step.
pub fn spawn_task_sync<F: FnOnce() -> T + Send + 'static, T: Send + 'static>(
    pool: &SyncPool,
    vdc: Arc<SyncVdc>,
    obj_versions: Vec<(ObjId, SeqNum)>,
    task_id: TaskId,
    Tracked(state): Tracked<&mut SyncVdcState>,
    body: F,
) -> (handle: PoolHandle<T>)
    requires
        vdc.state_matches(*old(state)),
        old(state).allocated_task_ids.contains(task_id),
        unique_obj_ids(obj_versions@),
        forall|i: int| 0 <= i < obj_versions@.len() ==> obj_versions@[i].1.value < u64::MAX,
        obj_versions_match_registered_view(old(state).registered, obj_versions@),
        forall|obj: ObjId|
            obj_versions_write_set(obj_versions@).contains(obj) && old(
                state,
            ).registered.contains_key(obj) ==> old(state).registered[obj].value < u64::MAX,
    ensures
        vdc.state_matches(*state),
        state.allocated_task_ids == old(state).allocated_task_ids,
        registered_view_after_sync_rt_registration(
            old(state).registered,
            state.registered,
            obj_versions@,
        ),
{
    let exec_bundle = vdc.register_task_bundle_with_state(task_id, &obj_versions, Tracked(state));
    pool.submit(move || run_registered_task(vdc, obj_versions, exec_bundle, body))
}

/// Spawn a task while preserving the proof-side registration witness across the
/// submission boundary.
pub fn spawn_task_sync_with_registration<F: FnOnce() -> T + Send + 'static, T: Send + 'static>(
    pool: &SyncPool,
    vdc: Arc<SyncVdc>,
    obj_versions: Vec<(ObjId, SeqNum)>,
    task_id: TaskId,
    Tracked(state): Tracked<&mut SyncVdcState>,
    Tracked(dep_state): Tracked<&DepState>,
    body: F,
) -> (task: SpawnedTask<T>)
    requires
        vdc.state_matches(*old(state)),
        old(state).allocated_task_ids.contains(task_id),
        unique_obj_ids(obj_versions@),
        forall|i: int| 0 <= i < obj_versions@.len() ==> obj_versions@[i].1.value < u64::MAX,
        obj_versions_match_registered_view(old(state).registered, obj_versions@),
        forall|obj: ObjId|
            obj_versions_write_set(obj_versions@).contains(obj) && old(
                state,
            ).registered.contains_key(obj) ==> old(state).registered[obj].value < u64::MAX,
        controller_inv(DepController { registered: old(state).registered }, *dep_state),
    ensures
        vdc.state_matches(*state),
        state.allocated_task_ids == old(state).allocated_task_ids,
        registered_view_after_sync_rt_registration(
            old(state).registered,
            state.registered,
            obj_versions@,
        ),
        task.registration@.registration.permit.task_id == task_id,
        task.registration@.registration.permit.writes == obj_versions_write_set(obj_versions@),
        forall|obj: ObjId|
            obj_versions_write_set(obj_versions@).contains(obj)
                ==> task.registration@.registration.controller.registered.contains_key(obj)
                && task.registration@.registration.controller.registered[obj].value
                == super::vdc::registered_version_from_view(old(state).registered, obj).value + 1,
        obj_versions_match_registered_view(old(state).registered, obj_versions@)
            ==> task.registration@.registration.permit.deps =~= super::vdc::first_occurrence_map(
            obj_versions@,
        ),
        wait_witnesses_match_permit(
            task.registration@.wait_witnesses,
            task.registration@.registration.permit,
        ),
        signal_obligations_match_permit(
            task.registration@.signal_obligations,
            task.registration@.registration.permit,
        ),
{
    let ghost registered_before = state.registered;
    let tracked registration = register_task_model_from_registered_view_with_witnesses(
        task_id,
        obj_versions@,
        registered_before,
        dep_state,
    );
    let tracked wait_batch = wait_batch_from_registration(&registration);
    let tracked signal_batch = signal_batch_from_registration(&registration);
    let exec_bundle = vdc.register_task_bundle_with_state(task_id, &obj_versions, Tracked(state));
    proof {
        lemma_prior_slots_match_wait_batch(
            obj_versions@,
            exec_bundle.prior_slots@,
            registration.registration.permit,
            wait_batch.wait_witnesses,
        );
        lemma_next_slots_match_signal_batch(
            obj_versions@,
            exec_bundle.next_slots@,
            registration.registration.permit,
            signal_batch.signal_obligations,
        );
    }
    let handle = pool.submit(
        move ||
            {
                run_registered_task_with_witnesses(
                    vdc,
                    obj_versions,
                    exec_bundle,
                    Tracked(wait_batch),
                    Tracked(signal_batch),
                    body,
                )
            },
    );

    SpawnedTask { handle, registration: Tracked(registration) }
}

} // verus!
