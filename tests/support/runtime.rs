use std::sync::Arc;
use std::vec::Vec;

use crate::framework::store::{ReadWrite, StoreHandle, TaskStore};
use crate::framework::types::{ObjId, SeqNum, INITIAL_VERSION};
use crate::verified_rt::{
    self, Authorities, InMemoryStore, TaskHandle, TaskSpec, TrustedPool, Vdc, VdcState,
};
use vstd::imap::IMap;
use vstd::prelude::*;

pub(crate) type DirectStore = StoreHandle<InMemoryStore<u64>, ReadWrite>;
pub(crate) type RuntimeHandles = (
    TrustedPool,
    Arc<DirectStore>,
    Vdc,
    Tracked<VdcState>,
    Tracked<Authorities>,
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
    let (mut vdc, Tracked(mut vdc_state)) = Vdc::with_capacity(init_objs.len());
    let ghost init_head = IMap::new(
        |obj: ObjId| exists|i: int| 0 <= i < init_objs@.len() && #[trigger] init_objs@[i] == obj,
        |_obj: ObjId| SeqNum { value: INITIAL_VERSION },
    );
    let tracked (authorities, initial_permits) = Authorities::new(init_head);
    vdc.register_initial_permissions(init_objs, Tracked(initial_permits), Tracked(&mut vdc_state));
    (pool, store, vdc, Tracked(vdc_state), Tracked(authorities))
}

/// Unchecked harness adapter: validate the footprint and allocate an ID before spawning.
/// The shared spawn path maintains history; this adapter does not verify its callers.
/// It assumes the deterministic-task contract for an unspecified task specification.
#[verifier::external_body]
pub(crate) fn spawn_task<T, F>(
    pool: &TrustedPool,
    store: Arc<DirectStore>,
    vdc: &mut Vdc,
    obj_versions: Vec<(ObjId, SeqNum)>,
    Tracked(vdc_state): Tracked<&mut VdcState>,
    Tracked(authorities): Tracked<&Authorities>,
    body: F,
) -> (handle: TaskHandle<T>) where
    F: FnOnce(&TaskStore<InMemoryStore<u64>>) -> (T, Vec<(ObjId, u64)>) + Send + 'static,
    T: Send + 'static,
 {
    let task_spec = TaskSpec::try_new(obj_versions).expect("invalid direct verified task spec");
    let task = vdc.next_task_id_with_state(Tracked(vdc_state)).expect("task IDs exhausted");
    verified_rt::spawn_task(
        pool,
        store,
        vdc,
        task_spec,
        task,
        Tracked(vdc_state),
        Tracked(authorities),
        Ghost::assume_new(),
        body,
    )
}

} // verus!
