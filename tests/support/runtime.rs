use std::sync::Arc;
use std::vec::Vec;

use crate::framework::store::{ReadWrite, StoreHandle, TaskStore};
use crate::framework::types::{ObjId, SeqNum};
use crate::verified_rt::{InMemoryStore, Runtime, TaskHandle, TaskSpec, TrustedPool};
use vstd::prelude::*;

pub(crate) type DirectStore = StoreHandle<InMemoryStore<u64>, ReadWrite>;
pub(crate) type DirectRuntime = Runtime<InMemoryStore<u64>>;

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
pub(crate) fn init_runtime(workers: usize, init_objs: &Vec<ObjId>) -> (result: DirectRuntime)
    requires
        workers > 0,
{
    let store = Arc::new(DirectStore::new(InMemoryStore::new()));
    Runtime::new(TrustedPool::new(workers), store, init_objs)
}

/// Unchecked harness adapter: validate the footprint and allocate an ID before spawning.
/// The shared spawn path maintains history; this adapter does not verify its callers.
/// It assumes the deterministic-task contract for an unspecified task specification.
#[verifier::external_body]
pub(crate) fn spawn_task<T, F>(
    rt: &mut DirectRuntime,
    obj_versions: Vec<(ObjId, SeqNum)>,
    body: F,
) -> (handle: TaskHandle<T>) where
    F: FnOnce(&TaskStore<InMemoryStore<u64>>) -> (T, Vec<(ObjId, u64)>) + Send + 'static,
    T: Send + 'static,
 {
    let task_spec = TaskSpec::try_new(obj_versions).expect("invalid direct verified task spec");
    let task = rt.next_task_id().expect("task IDs exhausted");
    rt.spawn(task_spec, task, Ghost::assume_new(), body)
}

} // verus!
