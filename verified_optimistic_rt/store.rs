//! Reference in-memory storage for optimistic epochs.
//!
//! Each sharded `HashMap` entry holds one object's value.
//! These plain Rust operations are trusted through the contracts on `StoreHandle<S, Optimistic>`.
#![cfg_attr(verus_keep_ghost, verus::trusted)]
use std::collections::HashMap;
use std::sync::{PoisonError, RwLock};

use crate::framework::store::{CommitStore, OptimisticCommitStore};
use crate::framework::types::{ObjId, TaskId};
use vstd::prelude::*;

verus! {

/// Sharded in-memory store with one entry per object value.
/// Shared callers lock one shard; callers holding `&mut self` skip the locks.
#[verifier::external_body]
#[verifier::reject_recursive_types(V)]
pub struct InMemoryOptimisticStore<V: Copy + Send + Sync> {
    shards: Vec<RwLock<Shard<V>>>,
}

} // verus!
const SHARD_BITS: u32 = 7;

type Shard<V> = HashMap<ObjId, V>;

// Fibonacci hashing spreads nearby IDs across shards.
fn shard_index(obj: &ObjId) -> usize {
    (obj.id.wrapping_mul(0x9E37_79B9_7F4A_7C15) >> (64 - SHARD_BITS)) as usize
}

// Exclusive access reaches a shard without locking it.
fn exclusive<V>(shard: &mut RwLock<Shard<V>>) -> &mut Shard<V> {
    shard.get_mut().unwrap_or_else(PoisonError::into_inner)
}

impl<V: Copy + Send + Sync> InMemoryOptimisticStore<V> {
    /// Create empty storage.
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
        }
    }

    fn shard(&self, obj: &ObjId) -> &RwLock<Shard<V>> {
        &self.shards[shard_index(obj)]
    }

    fn shard_mut(&mut self, obj: &ObjId) -> &mut Shard<V> {
        exclusive(&mut self.shards[shard_index(obj)])
    }
}

impl<V: Copy + Send + Sync> CommitStore for InMemoryOptimisticStore<V> {
    type Value = V;

    fn store_apply(&self, _task_id: TaskId, writes: &[(ObjId, V)]) {
        for (obj, value) in writes {
            self.shard(obj)
                .write()
                .unwrap_or_else(PoisonError::into_inner)
                .insert(*obj, *value);
        }
    }

    fn store_read(&self, obj: &ObjId) -> Option<V> {
        self.shard(obj)
            .read()
            .unwrap_or_else(PoisonError::into_inner)
            .get(obj)
            .copied()
    }
}

impl<V: Copy + Send + Sync> OptimisticCommitStore for InMemoryOptimisticStore<V> {
    fn store_contains(&mut self, obj: &ObjId) -> bool {
        self.shard_mut(obj).contains_key(obj)
    }

    fn store_write(&mut self, _task_id: TaskId, obj: &ObjId, value: V) {
        self.shard_mut(obj).insert(*obj, value);
    }

    fn store_clear(&mut self) {
        for shard in &mut self.shards {
            exclusive(shard).clear();
        }
    }

    // Both stores share one shard function, so shard i drains into store shard i.
    fn store_merge(&mut self, epoch_local_committed: &mut Self) {
        for (shard, writes) in self
            .shards
            .iter_mut()
            .zip(&mut epoch_local_committed.shards)
        {
            exclusive(shard).extend(exclusive(writes).drain());
        }
    }
}

impl<V: Copy + Send + Sync> Default for InMemoryOptimisticStore<V> {
    fn default() -> Self {
        Self::new()
    }
}
