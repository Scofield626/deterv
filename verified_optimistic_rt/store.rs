//! Reference in-memory storage for optimistic epochs.
use std::collections::HashMap;
use std::sync::{PoisonError, RwLock};

use crate::framework::store::{CommitStore, VersionedCommitStore};
use crate::framework::types::{ObjId, SeqNum, TaskId, INITIAL_VERSION};
use vstd::prelude::*;

verus! {

/// Sharded in-memory store with one entry per object value and version.
/// Shared callers lock one shard; callers holding `&mut self` skip the locks.
#[verifier::external_body]
#[verifier::reject_recursive_types(V)]
pub struct InMemoryVersionedStore<V: Clone + Send + Sync> {
    shards: Vec<RwLock<Shard<V>>>,
    // Incrementing the epoch clears all versions without visiting entries.
    epoch: u64,
}

} // verus!
const INITIAL: SeqNum = SeqNum {
    value: INITIAL_VERSION,
};
const SHARD_BITS: u32 = 7;

type Shard<V> = HashMap<ObjId, Entry<V>>;

// Fibonacci hashing spreads nearby IDs across shards.
fn shard_index(obj: &ObjId) -> usize {
    (obj.id.wrapping_mul(0x9E37_79B9_7F4A_7C15) >> (64 - SHARD_BITS)) as usize
}

/// One object's value and version; a version from an earlier epoch reads as initial.
struct Entry<V> {
    value: Option<V>,
    version: SeqNum,
    epoch: u64,
}

impl<V> Entry<V> {
    fn new(epoch: u64) -> Self {
        Entry {
            value: None,
            version: INITIAL,
            epoch,
        }
    }

    fn version(&self, epoch: u64) -> SeqNum {
        if self.epoch == epoch {
            self.version
        } else {
            INITIAL
        }
    }
}

impl<V: Clone + Send + Sync> InMemoryVersionedStore<V> {
    pub fn new() -> Self {
        Self::with_capacity(0)
    }

    pub fn with_capacity(capacity: usize) -> Self {
        let shards = 1 << SHARD_BITS;
        Self {
            shards: (0..shards)
                .map(|_| RwLock::new(HashMap::with_capacity(capacity.div_ceil(shards))))
                .collect(),
            epoch: 0,
        }
    }

    fn shard(&self, obj: &ObjId) -> &RwLock<Shard<V>> {
        &self.shards[shard_index(obj)]
    }

    fn shard_mut(&mut self, obj: &ObjId) -> &mut Shard<V> {
        self.shards[shard_index(obj)]
            .get_mut()
            .unwrap_or_else(PoisonError::into_inner)
    }
}

impl<V: Clone + Send + Sync> CommitStore for InMemoryVersionedStore<V> {
    type Value = V;

    fn store_apply(&self, _task_id: TaskId, writes: &[(ObjId, V)]) {
        for (obj, value) in writes {
            let mut shard = self
                .shard(obj)
                .write()
                .unwrap_or_else(PoisonError::into_inner);
            shard
                .entry(*obj)
                .or_insert_with(|| Entry::new(self.epoch))
                .value = Some(value.clone());
        }
    }

    fn store_read(&self, obj: &ObjId) -> Option<V> {
        let shard = self
            .shard(obj)
            .read()
            .unwrap_or_else(PoisonError::into_inner);
        shard.get(obj).and_then(|entry| entry.value.clone())
    }
}

impl<V: Clone + Send + Sync> VersionedCommitStore for InMemoryVersionedStore<V> {
    fn store_read_versioned(&self, obj: &ObjId) -> (Option<V>, SeqNum) {
        let shard = self
            .shard(obj)
            .read()
            .unwrap_or_else(PoisonError::into_inner);
        match shard.get(obj) {
            Some(entry) => (entry.value.clone(), entry.version(self.epoch)),
            None => (None, INITIAL),
        }
    }

    fn store_version(&mut self, obj: &ObjId) -> SeqNum {
        let epoch = self.epoch;
        self.shard_mut(obj)
            .get(obj)
            .map_or(INITIAL, |entry| entry.version(epoch))
    }

    fn store_write_advance(&mut self, _task_id: TaskId, obj: &ObjId, value: V) {
        let epoch = self.epoch;
        let entry = self
            .shard_mut(obj)
            .entry(*obj)
            .or_insert_with(|| Entry::new(epoch));
        entry.value = Some(value);
        entry.version = entry.version(epoch).next_exec();
        entry.epoch = epoch;
    }

    fn store_clear_versions(&mut self) {
        self.epoch += 1;
    }
}
