//! Reference in-memory runtime store for verified task execution.
use dashmap::DashMap;

use crate::framework::store::CommitStore;
use crate::framework::types::{ObjId, TaskId};
use vstd::prelude::*;

verus! {

/// Concurrent in-memory store backed by `DashMap`.
/// `Copy` values make reads and writes preserve each stored value exactly.
#[verifier::external_body]
#[verifier::reject_recursive_types(V)]
pub struct InMemoryStore<V: Copy + Send + Sync> {
    data: DashMap<ObjId, V>,
}

} // verus!
impl<V: Copy + Send + Sync> InMemoryStore<V> {
    pub fn new() -> Self {
        Self {
            data: DashMap::new(),
        }
    }
}

impl<V: Copy + Send + Sync> CommitStore for InMemoryStore<V> {
    type Value = V;

    fn store_apply(&self, _task_id: TaskId, writes: &[(ObjId, V)]) {
        for (obj, value) in writes {
            self.data.insert(*obj, *value);
        }
    }

    fn store_read(&self, obj: &ObjId) -> Option<V> {
        self.data.get(obj).map(|value| *value)
    }
}
