#![cfg_attr(verus_keep_ghost, verus::trusted)]
use super::types::ObjId;

/// User-implemented storage operations.
///
/// The framework verifies dependency ordering and ghost-state evolution, while
/// trusting the store implementation to apply and serve concrete values.
pub trait CommitStore: Send + Sync {
    type Value: Send;

    /// Apply a task's writes in slice order, including duplicate object IDs.
    fn store_apply(&self, task_id: u64, writes: &[(ObjId, Self::Value)]);

    /// Read an object's current runtime value.
    fn store_read(&self, obj: &ObjId) -> Option<Self::Value>;
}

/// Exclusive-access operations for optimistic epochs, under the same trust as `CommitStore`.
/// They run while the caller owns the store, so they need no locks.
pub trait OptimisticCommitStore: CommitStore {
    /// Whether the object has a value.
    fn store_contains(&mut self, obj: &ObjId) -> bool;

    /// Write one object's value.
    fn store_write(&mut self, task_id: u64, obj: &ObjId, value: Self::Value);

    /// Remove every object.
    fn store_clear(&mut self);

    /// Move every object of `epoch_local_committed` into this store, overwriting existing values.
    /// Afterwards, `epoch_local_committed` is empty.
    fn store_merge(&mut self, epoch_local_committed: &mut Self);
}
