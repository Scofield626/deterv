use std::sync::Arc;

use dashmap::{mapref::entry::Entry, DashMap};
use tokio::sync::Notify;

use super::types::{ObjId, SeqNum, TaskID, INITIAL_VERSION};

/// Notify handle paired with the task that created it.
pub type TaskHandle = (TaskID, Arc<Notify>);
pub type TaskEntry = Option<TaskHandle>;
pub type ObjectTaskMap = DashMap<(ObjId, SeqNum), TaskEntry>;

/// The dependency controller dynamically maintains inter-task dependency
/// graphs due to overlapped resource accesses.
///
/// Adapted from `remora/src/executor/versioned_dependency_controller.rs`.
pub struct VersionedDependencyController {
    /// Tail task for each `(object, version)` slot.
    obj_task_map: ObjectTaskMap,
    /// The initial version.
    initial_version: SeqNum,
}

impl Default for VersionedDependencyController {
    fn default() -> Self {
        Self::new()
    }
}

impl VersionedDependencyController {
    pub fn new() -> Self {
        Self {
            obj_task_map: DashMap::new(),
            initial_version: SeqNum::new(INITIAL_VERSION),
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
    pub fn get_prior_dependency_and_update(
        &self,
        task_id: TaskID,
        obj_versions: Vec<(ObjId, SeqNum)>,
        ignore_prior: bool,
        ignore_next: bool,
    ) -> (Vec<Arc<Notify>>, Vec<Arc<Notify>>) {
        let mut current_handles = Vec::new();
        let mut next_handles = Vec::new();

        for (obj_id, seq_num) in obj_versions.iter() {
            if *seq_num > self.initial_version && !ignore_prior {
                current_handles.push(self.entry_helper(*obj_id, *seq_num, task_id));
            }
            if !ignore_next {
                next_handles.push(self.entry_helper(*obj_id, seq_num.next(), task_id));
            }
        }

        (current_handles, next_handles)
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
        use std::sync::atomic::{AtomicU64, Ordering};
        static COUNTER: AtomicU64 = AtomicU64::new(1);
        ObjId::new(COUNTER.fetch_add(1, Ordering::Relaxed))
    }

    #[test]
    fn test_no_prior_dependencies() {
        let controller = VersionedDependencyController::default();
        let task_id = 1;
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

        let (prior1, current1) = controller.get_prior_dependency_and_update(
            1,
            vec![(obj_id, SeqNum::new(2))],
            false,
            false,
        );
        assert_eq!(prior1.len(), 0);

        let (prior2, current2) = controller.get_prior_dependency_and_update(
            2,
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

        let (_prior1, current1) =
            controller.get_prior_dependency_and_update(1, v1.clone(), false, false);
        let (prior2, _current2) =
            controller.get_prior_dependency_and_update(2, v2.clone(), false, false);

        assert_eq!(prior2.len(), v2.len());
        assert!(Arc::ptr_eq(&prior2[0], &current1[0]));
        assert!(Arc::ptr_eq(&prior2[1], &current1[1]));
    }

    #[test]
    fn test_ignore_prior_flag() {
        let controller = VersionedDependencyController::default();
        let obj_id = random_obj();
        let seq = SeqNum::new(3);

        controller.get_prior_dependency_and_update(1, vec![(obj_id, seq)], false, false);

        let (prior, next) =
            controller.get_prior_dependency_and_update(2, vec![(obj_id, seq)], true, false);
        assert_eq!(prior.len(), 0);
        assert_eq!(next.len(), 1);
    }

    #[test]
    fn test_ignore_next_flag() {
        let controller = VersionedDependencyController::default();
        let obj_id = random_obj();
        let seq = SeqNum::new(3);

        let (prior, next) =
            controller.get_prior_dependency_and_update(1, vec![(obj_id, seq)], false, true);
        assert_eq!(prior.len(), 1);
        assert_eq!(next.len(), 0);
    }

    #[test]
    fn test_both_flags_true() {
        let controller = VersionedDependencyController::default();
        let obj_id = random_obj();
        let seq = SeqNum::new(3);

        let (prior, next) =
            controller.get_prior_dependency_and_update(1, vec![(obj_id, seq)], true, true);
        assert_eq!(prior.len(), 0);
        assert_eq!(next.len(), 0);
        assert!(!controller.has_task_for_object(&obj_id, seq));
    }

    #[test]
    fn test_initial_version_behavior() {
        let controller = VersionedDependencyController::default();
        let obj_id = random_obj();

        // seq == initial_version (2): no prior
        let (prior, next) = controller.get_prior_dependency_and_update(
            1,
            vec![(obj_id, SeqNum::new(2))],
            false,
            false,
        );
        assert_eq!(prior.len(), 0);
        assert_eq!(next.len(), 1);

        // seq < initial_version: no prior
        let (prior, next) = controller.get_prior_dependency_and_update(
            2,
            vec![(obj_id, SeqNum::new(1))],
            false,
            false,
        );
        assert_eq!(prior.len(), 0);
        assert_eq!(next.len(), 1);
    }
}
