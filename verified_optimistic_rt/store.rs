//! Reference in-memory storage for optimistic epochs.
use std::sync::atomic::{AtomicU64, Ordering};

use dashmap::DashMap;

use crate::framework::store::{CommitStore, VersionedCommitStore};
use crate::framework::types::{ObjId, INITIAL_VERSION};
use vstd::prelude::*;

verus! {

/// Concurrent in-memory store with one `DashMap` entry per object value and version.
#[verifier::external_body]
#[verifier::reject_recursive_types(V)]
pub struct InMemoryVersionedStore<V: Clone + Send + Sync> {
    data: DashMap<ObjId, Entry<V>>,
    // Incrementing the epoch clears all versions without visiting entries.
    epoch: AtomicU64,
}

} // verus!
/// One object's value and version; a version from an earlier epoch reads as initial.
struct Entry<V> {
    value: Option<V>,
    version: u64,
    epoch: u64,
}

impl<V: Clone + Send + Sync> InMemoryVersionedStore<V> {
    pub fn new() -> Self {
        Self::with_capacity(0)
    }

    pub fn with_capacity(capacity: usize) -> Self {
        Self {
            data: DashMap::with_capacity(capacity),
            epoch: AtomicU64::new(0),
        }
    }

    // The epoch changes only between optimistic epochs, while the coordinator owns the store.
    fn current_version(&self, entry: &Entry<V>) -> u64 {
        if entry.epoch == self.epoch.load(Ordering::Relaxed) {
            entry.version
        } else {
            INITIAL_VERSION
        }
    }

    fn new_entry(&self) -> Entry<V> {
        Entry {
            value: None,
            version: INITIAL_VERSION,
            epoch: self.epoch.load(Ordering::Relaxed),
        }
    }
}

impl<V: Clone + Send + Sync> CommitStore for InMemoryVersionedStore<V> {
    type Value = V;

    fn store_apply(&self, _task_id: u64, writes: &[(ObjId, V)]) {
        for (obj, value) in writes {
            self.data
                .entry(*obj)
                .or_insert_with(|| self.new_entry())
                .value = Some(value.clone());
        }
    }

    fn store_read(&self, obj: &ObjId) -> Option<V> {
        self.data.get(obj).and_then(|entry| entry.value.clone())
    }
}

impl<V: Clone + Send + Sync> VersionedCommitStore for InMemoryVersionedStore<V> {
    fn store_read_versioned(&self, obj: &ObjId) -> (Option<V>, u64) {
        match self.data.get(obj) {
            Some(entry) => (entry.value.clone(), self.current_version(&entry)),
            None => (None, INITIAL_VERSION),
        }
    }

    fn store_version(&self, obj: &ObjId) -> u64 {
        self.data
            .get(obj)
            .map_or(INITIAL_VERSION, |entry| self.current_version(&entry))
    }

    fn store_write_advance(&self, _task_id: u64, obj: &ObjId, value: V) {
        let mut entry = self.data.entry(*obj).or_insert_with(|| self.new_entry());
        entry.value = Some(value);
        entry.version = self.current_version(&entry) + 1;
        entry.epoch = self.epoch.load(Ordering::Relaxed);
    }

    fn store_clear_versions(&self) {
        self.epoch.fetch_add(1, Ordering::Relaxed);
    }
}
