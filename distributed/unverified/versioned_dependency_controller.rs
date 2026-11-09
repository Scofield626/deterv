// Copyright (c) Mysten Labs, Inc.
// SPDX-License-Identifier: Apache-2.0
//! Wait slots are keyed by (object, version), so tasks may register in any order and skip versions.
use std::sync::Arc;

use dashmap::{mapref::entry::Entry, DashMap};
use tokio::sync::Notify;

use crate::unverified_rt::{ObjId, SeqNum, TaskID, INITIAL_VERSION};

/// Notify is similar to a channel but without sending any data.
pub type TaskHandle = (TaskID, Arc<Notify>);
pub type TaskEntry = Option<TaskHandle>;
pub type ObjectTaskMap = DashMap<(ObjId, SeqNum), TaskEntry>;

/// The dependency controller is responsible for dynamically maintaining
/// inter-task dependency graph due to overlapped resource accesses.
pub struct VersionedDependencyController {
    /// For each (object, version), the notify its producer signals and its readers await.
    obj_task_map: ObjectTaskMap,
    initial_version: SeqNum,
}

impl Default for VersionedDependencyController {
    fn default() -> Self {
        Self::new()
    }
}

impl VersionedDependencyController {
    pub fn new() -> Self {
        let obj_task_map: ObjectTaskMap = DashMap::new();

        Self {
            obj_task_map,
            initial_version: SeqNum::new(INITIAL_VERSION),
        }
    }

    /// A helper function to check the existing entry in the map, else create one and fill there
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

    /// Compute the next version number from a list of object versions
    #[inline]
    fn calculate_next_version(obj_versions: &[(ObjId, SeqNum)]) -> SeqNum {
        obj_versions
            .iter()
            .map(|(_, seq_num)| *seq_num)
            .max()
            .expect("No max key found, obj_versions is empty")
            .next()
    }

    /// Get handles for both current version and the next version
    /// the current handles are those to await upon
    /// the next handles are those to signal once completed
    pub fn get_prior_dependency_and_update(
        &self,
        task_id: TaskID,
        obj_versions: Vec<(ObjId, SeqNum)>,
        ignore_prior: bool,
        ignore_next: bool,
    ) -> (Vec<Arc<Notify>>, Vec<Arc<Notify>>) {
        let mut current_handles = Vec::new();
        let mut next_handles = Vec::new();

        let next_v = Self::calculate_next_version(&obj_versions);

        for (obj_id, seq_num) in obj_versions.iter() {
            if *seq_num > self.initial_version && !ignore_prior {
                current_handles.push(self.entry_helper(*obj_id, *seq_num, task_id));
            }
            if !ignore_next {
                next_handles.push(self.entry_helper(*obj_id, next_v, task_id));
            }
        }

        (current_handles, next_handles)
    }

    /// Removes dependencies for the given object versions.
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

    fn register(
        controller: &VersionedDependencyController,
        task_id: TaskID,
        versions: &[(u64, u64)],
        ignore_prior: bool,
        ignore_next: bool,
    ) -> (Vec<Arc<Notify>>, Vec<Arc<Notify>>) {
        let versions = versions
            .iter()
            .map(|&(object, version)| (ObjId::new(object), SeqNum::new(version)))
            .collect();
        controller.get_prior_dependency_and_update(task_id, versions, ignore_prior, ignore_next)
    }

    #[test]
    fn test_with_prior_dependencies_same_object_different_versions() {
        let controller = VersionedDependencyController::default();
        let (prior1, next1) = register(&controller, 1, &[(1, 2)], false, false);
        let (prior2, next2) = register(&controller, 2, &[(1, 3)], false, false);
        assert!(prior1.is_empty());
        assert_eq!(prior2.len(), 1);
        assert!(Arc::ptr_eq(&prior2[0], &next1[0]));
        assert!(!Arc::ptr_eq(&prior2[0], &next2[0]));
    }

    /// Every input's next version is one above the highest input version.
    #[test]
    fn test_partial_prior_dependencies_with_versions() {
        let controller = VersionedDependencyController::default();
        let (_, next1) = register(&controller, 1, &[(1, 2), (2, 3)], false, false);
        let (prior2, _) = register(&controller, 2, &[(1, 4), (2, 4)], false, false);
        assert_eq!(prior2.len(), 2);
        assert!(Arc::ptr_eq(&prior2[0], &next1[0]));
        assert!(Arc::ptr_eq(&prior2[1], &next1[1]));
    }

    #[test]
    fn test_ignore_prior_flag() {
        let controller = VersionedDependencyController::default();
        let (prior, next) = register(&controller, 1, &[(1, 3)], true, false);
        assert_eq!((prior.len(), next.len()), (0, 1));
    }

    #[test]
    fn test_ignore_next_flag() {
        let controller = VersionedDependencyController::default();
        let (prior, next) = register(&controller, 1, &[(1, 3)], false, true);
        assert_eq!((prior.len(), next.len()), (1, 0));
    }

    /// A version at or below the initial version waits for nothing.
    #[test]
    fn test_initial_version_behavior() {
        let controller = VersionedDependencyController::default();
        for (task_id, version) in [(1, INITIAL_VERSION), (2, INITIAL_VERSION - 1)] {
            let (prior, next) = register(&controller, task_id, &[(1, version)], false, false);
            assert_eq!((prior.len(), next.len()), (0, 1));
        }
    }
}
