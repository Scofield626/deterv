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

use super::pool::{PoolHandle, TrustedPool};
use super::signal::{notify_successors_untyped, wait_on_prior_handles_untyped};
use super::state::VerifiedRtState;
use super::vdc::{
    first_occurrence_map, obj_versions_match_registered_view, obj_versions_write_set,
    registered_view_after_verified_rt_registration, TaskSpec, TrustedVdc,
    VerifiedRtExecHandleBundle,
};
use crate::framework::boundary::advance_head;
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
    vdc: Arc<TrustedVdc>,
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

fn register_task_with_rt_state(
    vdc: &TrustedVdc,
    task_spec: &TaskSpec,
    task_id: TaskId,
    Tracked(rt_state): Tracked<&mut VerifiedRtState>,
) -> (result: VerifiedRtExecHandleBundle)
    requires
        old(rt_state).inv(vdc),
        old(rt_state).allocated_task_ids.contains(task_id),
        !old(rt_state).completed_tasks.contains(task_id),
        task_spec.well_formed(),
        obj_versions_match_registered_view(old(rt_state).registered, task_spec.view()),
        forall|obj: ObjId|
            obj_versions_write_set(task_spec.view()).contains(obj) && old(
                rt_state,
            ).registered.contains_key(obj) ==> old(rt_state).registered[obj].value < u64::MAX,
        forall|obj: ObjId|
            obj_versions_write_set(task_spec.view()).contains(obj) ==> old(
                rt_state,
            ).head.contains_key(obj) && old(rt_state).head[obj].value >= first_occurrence_map(
                task_spec.view(),
            )[obj].value,
    ensures
        rt_state.inv(vdc),
        rt_state.allocated_task_ids == old(rt_state).allocated_task_ids,
        registered_view_after_verified_rt_registration(
            old(rt_state).registered,
            rt_state.registered,
            task_spec.view(),
        ),
        rt_state.head == advance_head(old(rt_state).head, obj_versions_write_set(task_spec.view())),
        rt_state.completed_tasks == old(rt_state).completed_tasks.insert(task_id),
{
    let ghost old_state = *rt_state;
    let ghost obj_versions = task_spec.view();
    let obj_versions_exec = task_spec.as_vec();
    proof {
        assert(old_state.ghost_inv());
        assert(vdc.registered_view() == old_state.registered);
        assert(vdc.allocated_task_ids() == old_state.allocated_task_ids);
    }
    let (prior_handles, next_handles) = vdc.register_handles_primitive(
        task_id,
        obj_versions_exec,
        Ghost(old_state.registered),
        Ghost(old_state.allocated_task_ids),
    );
    let exec_bundle = VerifiedRtExecHandleBundle { prior_handles, next_handles };

    proof {
        assert(vdc.well_formed());
        assert(registered_view_after_verified_rt_registration(
            old_state.registered,
            vdc.registered_view(),
            obj_versions,
        ));
        rt_state.advance_for_spawn(vdc, task_id, obj_versions);
    }

    exec_bundle
}

/// Spawn a task onto the verified thread pool.
///
/// The coordinator calls this sequentially for each task.
///
/// Returns the pool handle for callers that need to join on the task result.
pub fn spawn_task_verified<F: FnOnce() -> T + Send + 'static, T: Send + 'static>(
    pool: &TrustedPool,
    vdc: Arc<TrustedVdc>,
    task_spec: TaskSpec,
    task_id: TaskId,
    Tracked(rt_state): Tracked<&mut VerifiedRtState>,
    body: F,
) -> (result: PoolHandle<T>)
    requires
        old(rt_state).inv(&vdc),
        old(rt_state).allocated_task_ids.contains(task_id),
        !old(rt_state).completed_tasks.contains(task_id),
        task_spec.well_formed(),
        obj_versions_match_registered_view(old(rt_state).registered, task_spec.view()),
        forall|obj: ObjId|
            obj_versions_write_set(task_spec.view()).contains(obj) && old(
                rt_state,
            ).registered.contains_key(obj) ==> old(rt_state).registered[obj].value < u64::MAX,
        forall|obj: ObjId|
            obj_versions_write_set(task_spec.view()).contains(obj) ==> old(
                rt_state,
            ).head.contains_key(obj) && old(rt_state).head[obj].value >= first_occurrence_map(
                task_spec.view(),
            )[obj].value,
    ensures
        rt_state.inv(&vdc),
        rt_state.allocated_task_ids == old(rt_state).allocated_task_ids,
        registered_view_after_verified_rt_registration(
            old(rt_state).registered,
            rt_state.registered,
            task_spec.view(),
        ),
        rt_state.head == advance_head(old(rt_state).head, obj_versions_write_set(task_spec.view())),
        rt_state.completed_tasks == old(rt_state).completed_tasks.insert(task_id),
{
    let exec_bundle = register_task_with_rt_state(&vdc, &task_spec, task_id, Tracked(rt_state));
    let obj_versions = task_spec.into_vec();
    proof {
        assert(vdc.well_formed());
    }
    let handle = pool.submit(move || run_registered_task(vdc, obj_versions, exec_bundle, body));
    handle
}

/// Spawn a fire-and-forget task onto the verified thread pool.
///
/// This is the lower-overhead path for batch scheduling when the caller does
/// not need a per-task join handle or result channel.
pub fn spawn_task_verified_detached<F: FnOnce() + Send + 'static>(
    pool: &TrustedPool,
    vdc: Arc<TrustedVdc>,
    task_spec: TaskSpec,
    task_id: TaskId,
    Tracked(rt_state): Tracked<&mut VerifiedRtState>,
    body: F,
)
    requires
        old(rt_state).inv(&vdc),
        old(rt_state).allocated_task_ids.contains(task_id),
        !old(rt_state).completed_tasks.contains(task_id),
        task_spec.well_formed(),
        obj_versions_match_registered_view(old(rt_state).registered, task_spec.view()),
        forall|obj: ObjId|
            obj_versions_write_set(task_spec.view()).contains(obj) && old(
                rt_state,
            ).registered.contains_key(obj) ==> old(rt_state).registered[obj].value < u64::MAX,
        forall|obj: ObjId|
            obj_versions_write_set(task_spec.view()).contains(obj) ==> old(
                rt_state,
            ).head.contains_key(obj) && old(rt_state).head[obj].value >= first_occurrence_map(
                task_spec.view(),
            )[obj].value,
    ensures
        rt_state.inv(&vdc),
        rt_state.allocated_task_ids == old(rt_state).allocated_task_ids,
        registered_view_after_verified_rt_registration(
            old(rt_state).registered,
            rt_state.registered,
            task_spec.view(),
        ),
        rt_state.head == advance_head(old(rt_state).head, obj_versions_write_set(task_spec.view())),
        rt_state.completed_tasks == old(rt_state).completed_tasks.insert(task_id),
{
    let exec_bundle = register_task_with_rt_state(&vdc, &task_spec, task_id, Tracked(rt_state));
    let obj_versions = task_spec.into_vec();
    proof {
        assert(vdc.well_formed());
    }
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
