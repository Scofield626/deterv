//! Reference in-memory storage for optimistic epochs.
//!
//! Each sharded `HashMap` entry holds an object's value, version, and epoch.
//! Clearing versions advances the store epoch; older entries keep their values and read as initial versions.
//! These plain Rust operations are trusted through the contracts on `StoreHandle<S, Optimistic>`.
use std::collections::HashMap;
use std::sync::{PoisonError, RwLock};

use crate::framework::store::{CommitStore, OptimisticCommitStore};
use crate::framework::types::{ObjId, SeqNum, TaskId, INITIAL_VERSION};
use vstd::prelude::*;

verus! {

/// Sharded in-memory store with one entry per object value and version.
/// Shared callers lock one shard; callers holding `&mut self` skip the locks.
#[verifier::external_body]
#[verifier::reject_recursive_types(V)]
pub struct InMemoryOptimisticStore<V: Copy + Send + Sync> {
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

impl<V: Copy + Send + Sync> InMemoryOptimisticStore<V> {
    /// Create empty storage with initial object versions.
    pub fn new() -> Self {
        Self::with_capacity(0)
    }

    /// Create empty storage with space reserved for object entries.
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

impl<V: Copy + Send + Sync> CommitStore for InMemoryOptimisticStore<V> {
    type Value = V;

    // Replace values without advancing versions.
    fn store_apply(&self, _task_id: TaskId, writes: &[(ObjId, V)]) {
        for (obj, value) in writes {
            let mut shard = self
                .shard(obj)
                .write()
                .unwrap_or_else(PoisonError::into_inner);
            shard
                .entry(*obj)
                .or_insert_with(|| Entry::new(self.epoch))
                .value = Some(*value);
        }
    }

    fn store_read(&self, obj: &ObjId) -> Option<V> {
        let shard = self
            .shard(obj)
            .read()
            .unwrap_or_else(PoisonError::into_inner);
        shard.get(obj).and_then(|entry| entry.value)
    }
}

impl<V: Copy + Send + Sync> OptimisticCommitStore for InMemoryOptimisticStore<V> {
    // Hold one shard guard so the value and version describe the same write.
    fn store_read_versioned(&self, obj: &ObjId) -> (Option<V>, SeqNum) {
        let shard = self
            .shard(obj)
            .read()
            .unwrap_or_else(PoisonError::into_inner);
        match shard.get(obj) {
            Some(entry) => (entry.value, entry.version(self.epoch)),
            None => (None, INITIAL),
        }
    }

    fn store_version(&mut self, obj: &ObjId) -> SeqNum {
        let epoch = self.epoch;
        self.shard_mut(obj)
            .get(obj)
            .map_or(INITIAL, |entry| entry.version(epoch))
    }

    // The validator calls this only for the first write to an object in a transaction.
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

    // Keep values and reset versions lazily, without visiting stored entries.
    // A reused epoch would revive old versions, so exhaustion stops the store.
    fn store_clear_versions(&mut self) {
        self.epoch = self.epoch.checked_add(1).expect("store epochs exhausted");
    }

    // Both stores share one shard function, so shard i drains into store shard i.
    fn store_merge(&mut self, epoch_local_committed: &mut Self) {
        let (epoch, committed_epoch) = (self.epoch, epoch_local_committed.epoch);
        for (shard, writes) in self
            .shards
            .iter_mut()
            .zip(&mut epoch_local_committed.shards)
        {
            let shard = shard.get_mut().unwrap_or_else(PoisonError::into_inner);
            let writes = writes.get_mut().unwrap_or_else(PoisonError::into_inner);
            for (obj, write) in writes.drain() {
                let version = write.version(committed_epoch);
                if version != INITIAL {
                    let entry = shard.entry(obj).or_insert_with(|| Entry::new(epoch));
                    if write.value.is_some() {
                        entry.value = write.value;
                    }
                    entry.version = version;
                    entry.epoch = epoch;
                }
            }
        }
    }
}

impl<V: Copy + Send + Sync> Default for InMemoryOptimisticStore<V> {
    fn default() -> Self {
        Self::new()
    }
}
