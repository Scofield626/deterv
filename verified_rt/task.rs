// Copyright (c) Mysten Labs, Inc.
// SPDX-License-Identifier: Apache-2.0
#![deny(unsafe_code)]
//! Task lifecycle using a thread pool with synchronous primitives.
//!
//! `spawn_task_verified` and `spawn_task_verified_detached` replace
//! `unverified_rt::spawn_task` with pool-based implementations using
//! synchronous primitives that live entirely in the Verus world.
use std::sync::Arc;
use std::vec::Vec;

use super::pool::{PoolHandle, VerifiedPool};
use super::signal::{notify_successors_untyped, wait_on_prior_handles_untyped};
use super::vdc::{
    obj_versions_match_registered_view, obj_versions_write_set,
    registered_view_after_verified_rt_registration, TaskSpec, VerifiedRtExecHandleBundle,
    VerifiedVdc, VerifiedVdcState,
};
use crate::framework::types::*;
use vstd::prelude::*;

verus! {

#[verifier::external_body]
fn invoke_task_body<F: FnOnce() -> T + Send + 'static, T: Send + 'static>(body: F) -> (value: T) {
    body()
}

#[verifier::external_body]
fn invoke_task_body_detached<F: FnOnce() + Send + 'static>(body: F) {
    body()
}

/// Worker function executed on the thread pool.
fn run_registered_task<F: FnOnce() -> T + Send + 'static, T: Send + 'static>(
    vdc: Arc<VerifiedVdc>,
    obj_versions: Vec<(ObjId, SeqNum)>,
    exec_bundle: VerifiedRtExecHandleBundle,
    body: F,
) -> (value: T)
    requires
        vdc.well_formed(),
{
    let VerifiedRtExecHandleBundle { prior_handles, next_handles } = exec_bundle;
    wait_on_prior_handles_untyped(&prior_handles);

    // Fast path: if all objects are at INITIAL_VERSION, no prior slots were
    // inserted into the VDC map, so remove_prior would be n no-op DashMap
    // lookups.  Skip the call entirely when prior_handles is empty.
    if prior_handles.len() > 0 {
        vdc.remove_prior(&obj_versions);
    }
    let value = invoke_task_body(body);

    notify_successors_untyped(&next_handles);
    value
}

/// Spawn a task onto the verified thread pool.
///
/// The coordinator calls this sequentially for each task.
///
/// Returns the pool handle for callers that need to join on the task result.
pub fn spawn_task_verified<F: FnOnce() -> T + Send + 'static, T: Send + 'static>(
    pool: &VerifiedPool,
    vdc: Arc<VerifiedVdc>,
    task_spec: TaskSpec,
    task_id: TaskId,
    Tracked(vdc_state): Tracked<&mut VerifiedVdcState>,
    body: F,
) -> (result: PoolHandle<T>)
    requires
// --- VDC state ---

        vdc.state_matches(*old(vdc_state)),
        old(vdc_state).allocated_task_ids.contains(task_id),
        task_spec.well_formed(),
        obj_versions_match_registered_view(old(vdc_state).registered, task_spec.view()),
        forall|obj: ObjId|
            obj_versions_write_set(task_spec.view()).contains(obj) && old(
                vdc_state,
            ).registered.contains_key(obj) ==> old(vdc_state).registered[obj].value < u64::MAX,
    ensures
// --- VDC state post ---

        vdc.state_matches(*vdc_state),
        vdc_state.allocated_task_ids == old(vdc_state).allocated_task_ids,
        registered_view_after_verified_rt_registration(
            old(vdc_state).registered,
            vdc_state.registered,
            task_spec.view(),
        ),
{
    // VDC exec registration (creates DashMap slots + handles)
    let exec_bundle = vdc.register_task_bundle_with_state(task_id, &task_spec, Tracked(vdc_state));

    let obj_versions = task_spec.into_vec();
    let handle = pool.submit(move || run_registered_task(vdc, obj_versions, exec_bundle, body));
    handle
}

/// Spawn a fire-and-forget task onto the verified thread pool.
///
/// This is the lower-overhead path for batch scheduling when the caller does
/// not need a per-task join handle or result channel.
pub fn spawn_task_verified_detached<F: FnOnce() + Send + 'static>(
    pool: &VerifiedPool,
    vdc: Arc<VerifiedVdc>,
    task_spec: TaskSpec,
    task_id: TaskId,
    Tracked(vdc_state): Tracked<&mut VerifiedVdcState>,
    body: F,
)
    requires
        vdc.state_matches(*old(vdc_state)),
        old(vdc_state).allocated_task_ids.contains(task_id),
        task_spec.well_formed(),
        obj_versions_match_registered_view(old(vdc_state).registered, task_spec.view()),
        forall|obj: ObjId|
            obj_versions_write_set(task_spec.view()).contains(obj) && old(
                vdc_state,
            ).registered.contains_key(obj) ==> old(vdc_state).registered[obj].value < u64::MAX,
    ensures
        vdc.state_matches(*vdc_state),
        vdc_state.allocated_task_ids == old(vdc_state).allocated_task_ids,
        registered_view_after_verified_rt_registration(
            old(vdc_state).registered,
            vdc_state.registered,
            task_spec.view(),
        ),
{
    let exec_bundle = vdc.register_task_bundle_with_state(task_id, &task_spec, Tracked(vdc_state));
    let obj_versions = task_spec.into_vec();
    pool.submit_detached(
        move ||
            {
                run_registered_task(
                    vdc,
                    obj_versions,
                    exec_bundle,
                    move || invoke_task_body_detached(body),
                )
            },
    );
}

} // verus!
