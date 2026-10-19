use std::collections::HashSet;
use std::sync::atomic::{AtomicU64, Ordering};
use std::sync::Arc;

use dashmap::{mapref::entry::Entry, DashMap};
use tokio::sync::Notify;

use super::fxhash::FxBuildHasher;
use super::types::{ObjId, SeqNum, TaskID, INITIAL_VERSION};

/// Notify handle paired with the task that created it.
pub type TaskHandle = (TaskID, Arc<Notify>);
pub type TaskEntry = Option<TaskHandle>;
pub type ObjectTaskMap = DashMap<(ObjId, SeqNum), TaskEntry, FxBuildHasher>;

pub(crate) fn dedup_obj_versions(obj_versions: Vec<(ObjId, SeqNum)>) -> Vec<(ObjId, SeqNum)> {
    let mut seen_objs: HashSet<ObjId> = HashSet::with_capacity(obj_versions.len());
    obj_versions
        .into_iter()
        .filter(|(obj, _)| seen_objs.insert(*obj))
        .collect()
}

/// The dependency controller dynamically maintains inter-task dependency
/// graphs due to overlapped resource accesses.
///
/// Adapted from `remora/src/executor/versioned_dependency_controller.rs`.
pub struct VersionedDependencyController {
    /// Tail task for each `(object, version)` slot.
    obj_task_map: ObjectTaskMap,
    /// The initial version.
    initial_version: SeqNum,
    /// Monotonic task ID allocator.  Guarantees uniqueness when callers
    /// use [`next_task_id`] instead of supplying their own IDs.
    next_id: AtomicU64,
    /// Debug-mode duplicate detection.  Only populated when
    /// `cfg(debug_assertions)` is active; zero-cost in release builds.
    #[cfg(debug_assertions)]
    seen_task_ids: DashMap<TaskID, ()>,
}

impl Default for VersionedDependencyController {
    fn default() -> Self {
        Self::new()
    }
}

impl VersionedDependencyController {
    pub fn new() -> Self {
        Self::with_capacity(0)
    }

    /// Reserve space for versioned dependency slots, including pending versions of one object.
    pub fn with_capacity(capacity: usize) -> Self {
        Self {
            obj_task_map: DashMap::with_capacity_and_hasher(capacity, FxBuildHasher),
            initial_version: SeqNum::new(INITIAL_VERSION),
            next_id: AtomicU64::new(0),
            #[cfg(debug_assertions)]
            seen_task_ids: DashMap::new(),
        }
    }

    /// Allocate a fresh, unique task ID.
    ///
    /// IDs are generated from a monotonic counter, so uniqueness is
    /// guaranteed for the lifetime of this controller.  This matches
    /// the ghost model's precondition `!completed_tasks.contains(task_id)`.
    pub fn next_task_id(&self) -> TaskID {
        self.next_id.fetch_add(1, Ordering::Relaxed)
    }

    #[inline]
    fn debug_check_task_id_fresh(&self, _task_id: TaskID) {
        #[cfg(debug_assertions)]
        {
            let prev = self.seen_task_ids.insert(_task_id, ());
            debug_assert!(
                prev.is_none(),
                "duplicate task_id {_task_id}: the ghost model requires \
                 !completed_tasks.contains(task_id)"
            );
        }
    }

    /// Checks if a given `(ObjId, SeqNum)` has an associated task.
    pub fn has_task_for_object(&self, obj_id: &ObjId, seq_num: SeqNum) -> bool {
        self.obj_task_map.contains_key(&(*obj_id, seq_num))
    }

    /// Look up or create a notify entry for `(obj_id, seq_num)`.
    #[inline]
    fn entry_helper(&self, obj_id: ObjId, seq_num: SeqNum, task_id: TaskID) -> Arc<Notify> {
        match self.obj_task_map.entry((obj_id, seq_num)) {
            Entry::Occupied(entry) => entry.get().as_ref().unwrap().1.clone(),
            Entry::Vacant(entry) => {
                let notify = Arc::new(Notify::new());
                entry.insert(Some((task_id, notify.clone())));
                notify
            }
        }
    }

    /// Get handles for prior dependencies (to await) and next dependencies (to signal).
    ///
    /// For each `(obj, seq_num)` in `obj_versions`:
    /// - If `seq_num > initial_version` and `!ignore_prior`: get/create Notify at
    ///   `(obj, seq_num)` → prior handle (to await).
    /// - If `!ignore_next`: get/create Notify at `(obj, seq_num.next())` → next handle
    ///   (to signal). Each object gets its own per-object `+1`, matching the ghost
    ///   model's `register_task` which bumps `registered[obj]` independently.
    ///
    /// # Panics (debug builds only)
    ///
    /// Panics if `task_id` was already used with this controller, catching
    /// violations of the ghost model's uniqueness precondition early.
    pub(crate) fn get_prior_dependency_and_update_unique(
        &self,
        task_id: TaskID,
        obj_versions: &[(ObjId, SeqNum)],
        ignore_prior: bool,
        ignore_next: bool,
    ) -> (Vec<Arc<Notify>>, Vec<Arc<Notify>>) {
        self.debug_check_task_id_fresh(task_id);

        let mut current_handles = Vec::with_capacity(obj_versions.len());
        let mut next_handles = Vec::with_capacity(obj_versions.len());

        for &(obj_id, seq_num) in obj_versions {
            if seq_num > self.initial_version && !ignore_prior {
                current_handles.push(self.entry_helper(obj_id, seq_num, task_id));
            }
            if !ignore_next {
                next_handles.push(self.entry_helper(obj_id, seq_num.next(), task_id));
            }
        }

        (current_handles, next_handles)
    }

    pub fn get_prior_dependency_and_update(
        &self,
        task_id: TaskID,
        obj_versions: Vec<(ObjId, SeqNum)>,
        ignore_prior: bool,
        ignore_next: bool,
    ) -> (Vec<Arc<Notify>>, Vec<Arc<Notify>>) {
        // Deduplicate by ObjId: the same object must not appear twice in a
        // write set. Duplicate entries would register two prior-handles for
        // the same Notify but only call notify_one() once, causing a permanent
        // deadlock in the second notified().await. Preserve insertion order so
        // caller-visible handle order stays deterministic.
        let deduped = dedup_obj_versions(obj_versions);
        self.get_prior_dependency_and_update_unique(task_id, &deduped, ignore_prior, ignore_next)
    }

    /// Removes dependencies for the given object versions.
    ///
    /// Called after a task has awaited all its prior dependencies. This is a
    /// pure cleanup operation that has no ghost-model counterpart because:
    ///   - The awaited `(obj, version)` slots are never read again — each
    ///     subsequent task registers at a strictly higher version.
    ///   - The ghost `DepController` tracks per-object high-water marks, not
    ///     individual slots, so removal doesn't affect `controller_inv`.
    ///   - See `sync/pessimistic/dep_controller.rs` for the full safety argument.
    #[inline]
    pub fn remove_dependency(&self, obj_versions: Vec<(ObjId, SeqNum)>) {
        for (obj_id, seq_num) in obj_versions {
            self.obj_task_map.remove(&(obj_id, seq_num));
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn random_obj() -> ObjId {
        static COUNTER: AtomicU64 = AtomicU64::new(1);
        ObjId::new(COUNTER.fetch_add(1, Ordering::Relaxed))
    }

    #[test]
    fn test_next_task_id_is_unique() {
        let controller = VersionedDependencyController::default();
        let id1 = controller.next_task_id();
        let id2 = controller.next_task_id();
        let id3 = controller.next_task_id();
        assert_ne!(id1, id2);
        assert_ne!(id2, id3);
        assert_ne!(id1, id3);
    }

    #[test]
    fn test_no_prior_dependencies() {
        let controller = VersionedDependencyController::default();
        let task_id = controller.next_task_id();
        let obj_versions = vec![
            (random_obj(), SeqNum::new(2)),
            (random_obj(), SeqNum::new(2)),
        ];

        let (prior_tasks, current_tasks) =
            controller.get_prior_dependency_and_update(task_id, obj_versions.clone(), false, false);

        assert_eq!(prior_tasks.len(), 0);
        assert_eq!(current_tasks.len(), obj_versions.len());
    }

    #[test]
    fn test_with_prior_dependencies_same_object_different_versions() {
        let controller = VersionedDependencyController::default();
        let obj_id = random_obj();

        let id1 = controller.next_task_id();
        let (prior1, current1) = controller.get_prior_dependency_and_update(
            id1,
            vec![(obj_id, SeqNum::new(2))],
            false,
            false,
        );
        assert_eq!(prior1.len(), 0);

        let id2 = controller.next_task_id();
        let (prior2, current2) = controller.get_prior_dependency_and_update(
            id2,
            vec![(obj_id, SeqNum::new(3))],
            false,
            false,
        );
        assert_eq!(prior2.len(), 1);
        assert!(Arc::ptr_eq(&prior2[0], &current1[0]));
        assert!(!Arc::ptr_eq(&prior2[0], &current2[0]));
        assert!(controller.has_task_for_object(&obj_id, SeqNum::new(3)));
    }

    #[test]
    fn test_partial_prior_dependencies_with_versions() {
        let controller = VersionedDependencyController::default();
        let obj_id1 = random_obj();
        let obj_id2 = random_obj();
        let v1 = vec![(obj_id1, SeqNum::new(2)), (obj_id2, SeqNum::new(2))];
        let v2 = vec![(obj_id1, SeqNum::new(3)), (obj_id2, SeqNum::new(3))];

        let id1 = controller.next_task_id();
        let (_prior1, current1) =
            controller.get_prior_dependency_and_update(id1, v1.clone(), false, false);
        let id2 = controller.next_task_id();
        let (prior2, _current2) =
            controller.get_prior_dependency_and_update(id2, v2.clone(), false, false);

        assert_eq!(prior2.len(), v2.len());
        assert!(Arc::ptr_eq(&prior2[0], &current1[0]));
        assert!(Arc::ptr_eq(&prior2[1], &current1[1]));
    }

    #[test]
    fn test_ignore_prior_flag() {
        let controller = VersionedDependencyController::default();
        let obj_id = random_obj();
        let seq = SeqNum::new(3);

        let id1 = controller.next_task_id();
        controller.get_prior_dependency_and_update(id1, vec![(obj_id, seq)], false, false);

        let id2 = controller.next_task_id();
        let (prior, next) =
            controller.get_prior_dependency_and_update(id2, vec![(obj_id, seq)], true, false);
        assert_eq!(prior.len(), 0);
        assert_eq!(next.len(), 1);
    }

    #[test]
    fn test_ignore_next_flag() {
        let controller = VersionedDependencyController::default();
        let obj_id = random_obj();
        let seq = SeqNum::new(3);

        let id1 = controller.next_task_id();
        let (prior, next) =
            controller.get_prior_dependency_and_update(id1, vec![(obj_id, seq)], false, true);
        assert_eq!(prior.len(), 1);
        assert_eq!(next.len(), 0);
    }

    #[test]
    fn test_both_flags_true() {
        let controller = VersionedDependencyController::default();
        let obj_id = random_obj();
        let seq = SeqNum::new(3);

        let id1 = controller.next_task_id();
        let (prior, next) =
            controller.get_prior_dependency_and_update(id1, vec![(obj_id, seq)], true, true);
        assert_eq!(prior.len(), 0);
        assert_eq!(next.len(), 0);
        assert!(!controller.has_task_for_object(&obj_id, seq));
    }

    #[test]
    fn test_initial_version_behavior() {
        let controller = VersionedDependencyController::default();
        let obj_id = random_obj();

        // seq == initial_version (2): no prior
        let id1 = controller.next_task_id();
        let (prior, next) = controller.get_prior_dependency_and_update(
            id1,
            vec![(obj_id, SeqNum::new(2))],
            false,
            false,
        );
        assert_eq!(prior.len(), 0);
        assert_eq!(next.len(), 1);

        // seq < initial_version: no prior
        let id2 = controller.next_task_id();
        let (prior, next) = controller.get_prior_dependency_and_update(
            id2,
            vec![(obj_id, SeqNum::new(1))],
            false,
            false,
        );
        assert_eq!(prior.len(), 0);
        assert_eq!(next.len(), 1);
    }

    #[test]
    #[should_panic(expected = "duplicate task_id")]
    fn test_duplicate_task_id_panics() {
        let controller = VersionedDependencyController::default();
        let obj_id = random_obj();

        // Same task_id used twice — must panic in debug builds
        controller.get_prior_dependency_and_update(
            42,
            vec![(obj_id, SeqNum::new(2))],
            false,
            false,
        );
        controller.get_prior_dependency_and_update(
            42,
            vec![(obj_id, SeqNum::new(3))],
            false,
            false,
        );
    }
}
