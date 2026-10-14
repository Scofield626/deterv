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

/// Single-version storage for optimistic epochs.
///
/// Values and versions belong to the same entry, including absent values.
/// The runtime joins readers before committing and uses one commit coordinator.
/// Implementations need not provide atomic batches or retain historical values.
pub trait VersionedCommitStore: CommitStore {
    /// Start an epoch at `INITIAL_VERSION`, preserving all values.
    fn reset_versions(&mut self);

    /// Read the current value and its version together.
    fn read_versioned(&self, obj: &ObjId) -> (Option<Self::Value>, u64);

    /// Read only the version. Override this to avoid copying a value during validation.
    fn version(&self, obj: &ObjId) -> u64 {
        self.read_versioned(obj).1
    }

    /// Apply ordered writes, then advance each accessed object once.
    /// `access` contains distinct objects and includes every write key.
    /// Read-only and absent accesses also advance; versions must not overflow.
    fn commit_versioned(&self, task_id: u64, writes: &[(ObjId, Self::Value)], access: &[ObjId]);
}
