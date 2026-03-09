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
use super::signal::{notify_successors_for_signal_batch, wait_on_prior_handles, SyncNotify};
use super::vdc::{
    obj_versions_match_registered_view, obj_versions_write_set,
    register_task_model_from_registered_view_with_witnesses,
    registered_view_after_sync_rt_registration, signal_batch_from_registration,
    signal_obligations_match_permit, unique_obj_ids, wait_batch_from_registration,
    wait_witnesses_match_permit, SyncRtRegistrationWitness, SyncRtSignalWitnessBatch,
    SyncRtWaitWitnessBatch, SyncVdc, SyncVdcState,
};
use crate::framework::ghost_state::DepState;
use crate::framework::types::*;
use crate::sync::pessimistic::dep_controller::{controller_inv, DepController};
use vstd::map::Map;
use vstd::prelude::*;
use vstd::set::Set;

verus! {

#[verifier::external_body]
fn invoke_task_body<F: FnOnce() -> T + Send + 'static, T: Send + 'static>(body: F) -> (value: T) {
    body()
}

fn run_registered_task<F: FnOnce() -> T + Send + 'static, T: Send + 'static>(
    vdc: Arc<SyncVdc>,
    obj_versions: Vec<(ObjId, SeqNum)>,
    prior_handles: Vec<Arc<SyncNotify>>,
    next_handles: Vec<Arc<SyncNotify>>,
    body: F,
) -> (value: T)
    requires
        vdc.well_formed(),
{
    wait_on_prior_handles(
        &prior_handles,
        Tracked(SyncRtWaitWitnessBatch { wait_witnesses: Map::empty() }),
    );

    vdc.remove_prior(&obj_versions);

    let value = invoke_task_body(body);

    notify_successors_for_signal_batch(
        &next_handles,
        Tracked(
            SyncRtSignalWitnessBatch { writes: Set::empty(), signal_obligations: Map::empty() },
        ),
    );
    value
}

fn run_registered_task_with_witnesses<F: FnOnce() -> T + Send + 'static, T: Send + 'static>(
    vdc: Arc<SyncVdc>,
    obj_versions: Vec<(ObjId, SeqNum)>,
    prior_handles: Vec<Arc<SyncNotify>>,
    next_handles: Vec<Arc<SyncNotify>>,
    Tracked(wait_batch): Tracked<SyncRtWaitWitnessBatch>,
    Tracked(signal_batch): Tracked<SyncRtSignalWitnessBatch>,
    body: F,
) -> (value: T)
    requires
        vdc.well_formed(),
{
    wait_on_prior_handles(&prior_handles, Tracked(wait_batch));

    vdc.remove_prior(&obj_versions);

    let value = invoke_task_body(body);

    notify_successors_for_signal_batch(&next_handles, Tracked(signal_batch));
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
    let (prior_handles, next_handles) = vdc.register_task_with_state(
        task_id,
        &obj_versions,
        Tracked(state),
    );
    pool.submit(move || run_registered_task(vdc, obj_versions, prior_handles, next_handles, body))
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
    let (prior_handles, next_handles) = vdc.register_task_with_state(
        task_id,
        &obj_versions,
        Tracked(state),
    );
    let handle = pool.submit(
        move ||
            {
                run_registered_task_with_witnesses(
                    vdc,
                    obj_versions,
                    prior_handles,
                    next_handles,
                    Tracked(wait_batch),
                    Tracked(signal_batch),
                    body,
                )
            },
    );

    SpawnedTask { handle, registration: Tracked(registration) }
}

} // verus!
