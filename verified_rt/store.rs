//! Reference in-memory runtime store for verified task execution.
use dashmap::DashMap;

use crate::framework::store::{CommitStore, VersionedCommitStore};
use crate::framework::types::{ObjId, INITIAL_VERSION};
use vstd::prelude::*;

verus! {

/// Concurrent in-memory store backed by `DashMap`.
#[verifier::external_body]
#[verifier::reject_recursive_types(V)]
pub struct InMemoryStore<V: Clone + Send + Sync> {
    data: DashMap<ObjId, (u64, Option<V>)>,
}

} // verus!
impl<V: Clone + Send + Sync> InMemoryStore<V> {
    pub fn new() -> Self {
        Self {
            data: DashMap::new(),
        }
    }
}

impl<V: Clone + Send + Sync> CommitStore for InMemoryStore<V> {
    type Value = V;

    fn store_apply(&self, _task_id: u64, writes: &[(ObjId, V)]) {
        for (obj, value) in writes {
            let mut entry = self.data.entry(*obj).or_insert((INITIAL_VERSION, None));
            entry.1 = Some(value.clone());
        }
    }

    fn store_read(&self, obj: &ObjId) -> Option<V> {
        self.data.get(obj).and_then(|entry| entry.1.clone())
    }
}

impl<V: Clone + Send + Sync> VersionedCommitStore for InMemoryStore<V> {
    fn reset_versions(&mut self) {
        for mut entry in self.data.iter_mut() {
            entry.0 = INITIAL_VERSION;
        }
    }

    fn read_versioned(&self, obj: &ObjId) -> (Option<V>, u64) {
        match self.data.get(obj) {
            Some(entry) => (entry.1.clone(), entry.0),
            None => (None, INITIAL_VERSION),
        }
    }

    fn version(&self, obj: &ObjId) -> u64 {
        self.data.get(obj).map_or(INITIAL_VERSION, |entry| entry.0)
    }

    fn commit_versioned(&self, task_id: u64, writes: &[(ObjId, V)], access: &[ObjId]) {
        self.store_apply(task_id, writes);
        for obj in access {
            let mut entry = self.data.entry(*obj).or_insert((INITIAL_VERSION, None));
            entry.0 = entry.0.checked_add(1).expect("object version overflow");
        }
    }
}
