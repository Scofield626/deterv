// Copyright (c) Mysten Labs, Inc.
// SPDX-License-Identifier: Apache-2.0
use std::sync::Arc;
use std::vec::Vec;

use crate::framework::store::{ReadWrite, StoreHandle, TaskStore};
use crate::framework::types::{ObjId, SeqNum, INITIAL_VERSION};
use crate::verified_rt::{
    spawn_task_verified_concurrent, ConcurrentRtState, InMemoryStore, TaskHandle, TaskSpec,
    TrustedPool, TrustedVdc, TrustedVdcState,
};
use vstd::map::Map;
use vstd::prelude::*;

pub(crate) type DirectStore = StoreHandle<InMemoryStore<u64>, ReadWrite>;
pub(crate) type RuntimeHandles = (
    TrustedPool,
    Arc<DirectStore>,
    Arc<TrustedVdc>,
    Tracked<TrustedVdcState>,
    Tracked<ConcurrentRtState>,
);

#[inline]
pub(crate) fn obj_id(id: u64) -> ObjId {
    ObjId { id }
}

#[inline]
pub(crate) fn seq_num(value: u64) -> SeqNum {
    SeqNum { value }
}

verus! {

#[verifier::external_body]
pub(crate) fn init_runtime(workers: usize, init_objs: &Vec<ObjId>) -> (result: RuntimeHandles)
    requires
        workers > 0,
{
    let pool = TrustedPool::new(workers);
    let store = Arc::new(StoreHandle::new(InMemoryStore::new()));
    let (vdc, Tracked(mut vdc_state)) = TrustedVdc::new();
    let vdc = Arc::new(vdc);
    let ghost init_head = Map::new(
        |obj: ObjId| exists|i: int| 0 <= i < init_objs@.len() && #[trigger] init_objs@[i] == obj,
        |_obj: ObjId| SeqNum { value: INITIAL_VERSION },
    );
    let tracked (conc_state, initial_permits) = vdc.init_concurrent_state(init_head);
    vdc.pre_publish_initial_cells(init_objs, Tracked(initial_permits), Tracked(&mut vdc_state));
    (pool, store, vdc, Tracked(vdc_state), Tracked(conc_state))
}

/// Unchecked harness adapter: validate the footprint and allocate an ID before spawning.
/// The shared spawn path maintains history; this adapter does not verify its callers.
#[verifier::external_body]
pub(crate) fn spawn_task<T, F>(
    pool: &TrustedPool,
    store: Arc<DirectStore>,
    vdc: Arc<TrustedVdc>,
    obj_versions: Vec<(ObjId, SeqNum)>,
    Tracked(vdc_state): Tracked<&mut TrustedVdcState>,
    Tracked(conc_state): Tracked<&mut ConcurrentRtState>,
    body: F,
) -> (handle: TaskHandle<T>) where
    F: FnOnce(&TaskStore<InMemoryStore<u64>>) -> (T, Vec<(ObjId, u64)>) + Send + 'static,
    T: Send + 'static,
 {
    let task_spec = TaskSpec::try_new(obj_versions).expect("invalid direct verified task spec");
    let task = vdc.next_task_id_with_state(Tracked(vdc_state)).expect("task IDs exhausted");
    spawn_task_verified_concurrent(
        pool,
        store,
        vdc,
        task_spec,
        task,
        Tracked(vdc_state),
        Tracked(conc_state),
        body,
    )
}

} // verus!
