use std::sync::Arc;
use std::vec::Vec;

use crate::framework::spec::task::{Task, TaskOutput, TaskView};
use crate::framework::store::{ReadWrite, StoreHandle};
use crate::framework::types::{ObjId, SeqNum};
use crate::verified::pes::{InMemoryStore, Runtime, TaskSpec};
use crate::verified::pool::TrustedPool;
use vstd::prelude::*;

pub(crate) type DirectStore = StoreHandle<InMemoryStore<u64>, ReadWrite>;
/// A run of unchecked closures of type `F`.
pub(crate) type DirectRuntime<F> = Runtime<InMemoryStore<u64>, Unchecked<F>>;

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
pub(crate) fn init_runtime<T: Task<u64>>(workers: usize, init_objs: &Vec<ObjId>) -> (result:
    Runtime<InMemoryStore<u64>, T>)
    requires
        workers > 0,
{
    let store = Arc::new(DirectStore::new(InMemoryStore::new()));
    Runtime::new(TrustedPool::new(workers), store, init_objs)
}

/// Reads through any `TaskView`, for an unverified closure.
#[verifier::external_body]
#[verifier::reject_recursive_types(V)]
pub(crate) struct Reader<'a, V> {
    get: &'a mut dyn FnMut(ObjId) -> Option<V>,
}

impl<V> Reader<'_, V> {
    #[verifier::external_body]
    pub(crate) fn get(&mut self, object: ObjId) -> Option<V> {
        (self.get)(object)
    }
}

/// Unchecked harness adapter: an unverified closure as a task.
/// It assumes the deterministic-task contract for an unspecified task specification.
pub(crate) struct Unchecked<F>(pub(crate) F);

impl<V, R, F: Fn(&mut Reader<V>) -> (R, Vec<(ObjId, V)>)> Task<V> for Unchecked<F> {
    type Output = R;

    uninterp spec fn semantics(&self, state: IMap<ObjId, V>) -> TaskOutput<V, R>;

    #[verifier::external_body]
    fn run<View: TaskView<V>>(&self, view: &mut View) -> (R, Vec<(ObjId, V)>) {
        (self.0)(&mut Reader { get: &mut |object| view.get(object) })
    }
}

/// Unchecked harness adapter: validate the footprint and allocate an ID before spawning.
/// The shared spawn path maintains history; this adapter does not verify its callers.
#[verifier::external_body]
pub(crate) fn spawn_task<R, F>(
    rt: &mut DirectRuntime<F>,
    obj_versions: Vec<(ObjId, SeqNum)>,
    body: F,
) where
    F: Fn(&mut Reader<u64>) -> (R, Vec<(ObjId, u64)>) + Send + 'static,
    R: Send + 'static,
 {
    let task_spec = TaskSpec::try_new(obj_versions).expect("invalid direct verified task spec");
    let task = rt.next_task_id().expect("task IDs exhausted");
    rt.spawn(task_spec, task, Unchecked(body))
}

} // verus!
