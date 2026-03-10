// Copyright (c) Mysten Labs, Inc.
// SPDX-License-Identifier: Apache-2.0
#![deny(unsafe_code)]
//! Task lifecycle using a thread pool with synchronous primitives.
//!
//! `spawn_task_sync` replaces `unverified_rt::spawn_task` with a pool-based
//! implementation using synchronous primitives that lives entirely in the
//! Verus world.
use std::result::Result;
use std::sync::Arc;
use std::vec::Vec;

use super::pool::{PoolHandle, SyncPool};
use super::signal::{notify_successors_untyped, wait_on_prior_handles_untyped};
use super::vdc::{
    obj_versions_match_registered_view, obj_versions_write_set,
    registered_view_after_sync_rt_registration, unique_obj_ids, SyncRtExecHandleBundle, SyncVdc,
    SyncVdcState,
};
use crate::framework::types::*;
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

} // verus!
