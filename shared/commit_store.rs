use super::types::{ObjId, SeqNum};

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

/// Version operations for optimistic epochs, under the same trust as `CommitStore`.
///
/// A version counts advances since the last `store_clear_versions`;
/// an object that has not advanced has the initial version.
/// Methods taking `&mut self` run while the caller owns the store, so they need no locks.
pub trait OptimisticCommitStore: CommitStore {
    /// Read an object's current value and version from one entry.
    fn store_read_versioned(&self, obj: &ObjId) -> (Option<Self::Value>, SeqNum);

    /// Read an object's current version.
    fn store_version(&mut self, obj: &ObjId) -> SeqNum;

    /// Apply one write and advance the object's version by one.
    fn store_write_advance(&mut self, task_id: u64, obj: &ObjId, value: Self::Value);

    /// Return every object to the initial version and keep its value.
    fn store_clear_versions(&mut self);

    /// Move each object `epoch_local_committed` advanced into this store, with value and version.
    /// Afterwards, `epoch_local_committed` has no advanced objects.
    fn store_merge(&mut self, epoch_local_committed: &mut Self);
}
