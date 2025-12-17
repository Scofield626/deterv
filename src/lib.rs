// Copyright (c) Mysten Labs, Inc.
// SPDX-License-Identifier: Apache-2.0
//
// Verified implementation of Versioned Dependency Controller
// Original implementation: https://github.com/Scofield626/sui/blob/simple-checkpoint/crates/remora/src/executor/versioned_dependency_controller.rs
//
// This implementation provides formal specifications (as comments) that could be verified using Verus.
// The actual implementation uses standard Rust with concurrent data structures.

use dashmap::{mapref::entry::Entry, DashMap};
use std::sync::Arc;

// Type aliases matching the original implementation
pub type TaskID = u64;
pub type ObjectID = u64;
pub type SequenceNumber = u64;

/// A notification handle for task synchronization
/// Similar to tokio::sync::Notify but simplified for verification
#[derive(Clone)]
pub struct TaskNotify {
    inner: Arc<()>,
}

impl TaskNotify {
    pub fn new() -> Self {
        Self {
            inner: Arc::new(()),
        }
    }

    /// Returns true if two notifies are the same instance
    pub fn ptr_eq(&self, other: &Self) -> bool {
        Arc::ptr_eq(&self.inner, &other.inner)
    }
}

impl Default for TaskNotify {
    fn default() -> Self {
        Self::new()
    }
}

/// A task handle containing task ID and notification mechanism
pub type TaskHandle = (TaskID, TaskNotify);
pub type TaskEntry = Option<TaskHandle>;
pub type ObjectTaskMap = DashMap<(ObjectID, SequenceNumber), TaskEntry>;

/// The Versioned Dependency Controller maintains inter-task dependency
/// graph due to overlapped resource accesses.
///
/// # Formal Specifications (Verus-style)
///
/// ## Invariants:
/// - `inv_initial_version`: initial_version is always 2
/// - `inv_valid_entries`: All entries in obj_task_map contain Some(TaskHandle)
///
/// ## Properties:
/// - `calculate_next_version` always returns a value strictly greater than all input versions
/// - `get_prior_dependency_and_update` maintains dependency ordering
/// - Operations preserve the initial_version invariant
pub struct VersionedDependencyController {
    /// Maps (ObjectID, SequenceNumber) to the tail task that accessed it
    obj_task_map: ObjectTaskMap,
    /// The initial version number (always 2)
    initial_version: SequenceNumber,
}

impl Default for VersionedDependencyController {
    fn default() -> Self {
        Self::new()
    }
}

impl VersionedDependencyController {
    /// Creates a new VersionedDependencyController
    ///
    /// # Postconditions (Verus-style):
    /// - ensures: initial_version == 2
    /// - ensures: obj_task_map is empty
    /// - ensures: inv_initial_version(result)
    pub fn new() -> Self {
        Self {
            obj_task_map: DashMap::new(),
            initial_version: 2,
        }
    }

    /// Checks if a given (ObjectID, SequenceNumber) has an associated task
    ///
    /// # Specification:
    /// - returns: true if obj_task_map contains key (obj_id, seq_num)
    pub fn has_task_for_object(&self, obj_id: &ObjectID, seq_num: SequenceNumber) -> bool {
        self.obj_task_map.contains_key(&(*obj_id, seq_num))
    }

    /// A helper function to check the existing entry in the map, else create one
    ///
    /// # Specification:
    /// - If entry exists: returns the existing TaskNotify
    /// - If entry doesn't exist: creates new entry with (task_id, new TaskNotify) and returns it
    /// - ensures: obj_task_map.contains_key((obj_id, seq_num))
    /// - ensures: result is a valid TaskNotify
    #[inline]
    fn entry_helper(
        &self,
        obj_id: ObjectID,
        seq_num: SequenceNumber,
        task_id: TaskID,
    ) -> TaskNotify {
        match self.obj_task_map.entry((obj_id, seq_num)) {
            Entry::Occupied(entry) => {
                entry.get().as_ref()
                    .expect("Invariant violation: map entry should always contain Some(TaskHandle)")
                    .1.clone()
            }
            Entry::Vacant(entry) => {
                let notify = TaskNotify::new();
                entry.insert(Some((task_id, notify.clone())));
                notify
            }
        }
    }

    /// Compute the next version number from a list of object versions
    ///
    /// # Specification:
    /// - requires: obj_versions is not empty
    /// - ensures: result == max({v | (_, v) in obj_versions}) + 1
    /// - ensures: forall i in 0..obj_versions.len(): result > obj_versions[i].1
    ///
    /// # Proof obligations:
    /// - Lemma: calculate_next_version always returns a value > all input versions
    /// - Proof: result = max + 1, and max >= all elements by definition of max
    ///
    /// # Panics:
    /// - If obj_versions is empty
    /// - If max sequence number is u64::MAX (overflow)
    #[inline]
    fn calculate_next_version(obj_versions: &[(ObjectID, SequenceNumber)]) -> SequenceNumber {
        let max_seq = obj_versions
            .iter()
            .map(|(_, seq_num)| *seq_num)
            .max()
            .expect("obj_versions must not be empty");
        
        max_seq.checked_add(1)
            .expect("Sequence number overflow: max sequence number is u64::MAX")
    }

    /// Get handles for both current version and the next version
    ///
    /// # Specification:
    /// - requires: !obj_versions.is_empty()
    /// - ensures: forall handle in current_handles: handle was created by previous task
    /// - ensures: forall handle in next_handles: handle was created for next_version
    /// - ensures: next_version == calculate_next_version(obj_versions)
    /// - ensures: if !ignore_prior && seq_num > initial_version: handle added to current_handles
    /// - ensures: if !ignore_next: handle added to next_handles
    /// - ensures: inv_initial_version is preserved
    ///
    /// The current handles are those to await upon (dependencies from prior tasks)
    /// The next handles are those to signal once completed (for future tasks)
    ///
    /// # Parameters:
    /// - `task_id`: The ID of the current task
    /// - `obj_versions`: List of (ObjectID, SequenceNumber) pairs that this task accesses
    /// - `ignore_prior`: If true, don't collect prior dependencies
    /// - `ignore_next`: If true, don't register next version handles
    ///
    /// # Returns:
    /// Tuple of (current_handles, next_handles) where:
    /// - current_handles: Notifications to wait on before executing
    /// - next_handles: Notifications for the next version to signal when done
    pub fn get_prior_dependency_and_update(
        &self,
        task_id: TaskID,
        obj_versions: Vec<(ObjectID, SequenceNumber)>,
        ignore_prior: bool,
        ignore_next: bool,
    ) -> (Vec<TaskNotify>, Vec<TaskNotify>) {
        let mut current_handles = Vec::new();
        let mut next_handles = Vec::new();

        // Calculate the next version: max(seq_nums) + 1
        // Proof obligation: next_v > all seq_nums in obj_versions
        let next_v = Self::calculate_next_version(&obj_versions);

        for (obj_id, seq_num) in obj_versions.iter() {
            // Collect prior dependencies if seq_num > initial_version and not ignored
            // This ensures we only track dependencies for versions after initial state
            if *seq_num > self.initial_version && !ignore_prior {
                current_handles.push(self.entry_helper(*obj_id, *seq_num, task_id));
            }

            // Register next version handles unless ignored
            // This creates forward dependencies for future tasks
            if !ignore_next {
                next_handles.push(self.entry_helper(*obj_id, next_v, task_id));
            }
        }

        (current_handles, next_handles)
    }

    /// Removes dependencies for the given object versions
    ///
    /// # Specification:
    /// - ensures: forall (obj_id, seq_num) in obj_versions:
    ///   !result.obj_task_map.contains_key((obj_id, seq_num))
    /// - ensures: inv_initial_version is preserved
    #[inline]
    pub fn remove_dependency(&self, obj_versions: Vec<(ObjectID, SequenceNumber)>) {
        for (obj_id, seq_num) in obj_versions {
            self.obj_task_map.remove(&(obj_id, seq_num));
        }
    }

    /// Internal method for getting the initial version (for testing)
    #[cfg(test)]
    pub fn get_initial_version(&self) -> SequenceNumber {
        self.initial_version
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_new_controller() {
        let vdc = VersionedDependencyController::new();
        assert_eq!(vdc.get_initial_version(), 2);
        assert_eq!(vdc.obj_task_map.len(), 0);
    }

    #[test]
    fn test_no_prior_dependencies() {
        let dependency_controller = VersionedDependencyController::default();
        let task_id = 1;
        let obj_id1 = 100;
        let obj_id2 = 200;
        let obj_versions = vec![(obj_id1, 2), (obj_id2, 2)];

        let (prior_tasks, current_tasks) = dependency_controller.get_prior_dependency_and_update(
            task_id,
            obj_versions.clone(),
            false,
            false,
        );

        // Prior tasks should be empty because seq_num == initial_version (not >)
        assert_eq!(
            prior_tasks.len(),
            0,
            "Prior tasks should not exist since seq_num equals initial_version"
        );

        assert_eq!(
            current_tasks.len(),
            obj_versions.len(),
            "Should create a new notify for each versioned ObjectID"
        );
    }

    #[test]
    fn test_with_prior_dependencies_same_object_different_versions() {
        let dependency_controller = VersionedDependencyController::default();
        let task_id1 = 1;
        let task_id2 = 2;
        let obj_id = 100;

        // First task accesses an object with version 2
        let (prior_tasks1, current_tasks1) = dependency_controller.get_prior_dependency_and_update(
            task_id1,
            vec![(obj_id, 2)],
            false,
            false,
        );

        assert_eq!(
            prior_tasks1.len(),
            0,
            "Prior tasks should not exist since seq_num equals initial_version"
        );

        // Second task accesses the same object but version 3
        let (prior_tasks2, current_tasks2) = dependency_controller.get_prior_dependency_and_update(
            task_id2,
            vec![(obj_id, 3)],
            false,
            false,
        );

        assert_eq!(
            prior_tasks2.len(),
            1,
            "Prior tasks should contain the notify from the previous task"
        );

        assert!(
            prior_tasks2[0].ptr_eq(&current_tasks1[0]),
            "The prior notify should match the first task's notify"
        );

        // Ensure a new notify is created for the next version
        assert!(
            !prior_tasks2[0].ptr_eq(&current_tasks2[0]),
            "New version should have a separate notify"
        );

        assert!(
            dependency_controller.has_task_for_object(&obj_id, 3),
            "The dependency controller should track the version"
        );
    }

    #[test]
    fn test_partial_prior_dependencies_with_versions() {
        let dependency_controller = VersionedDependencyController::default();
        let task_id1 = 1;
        let task_id2 = 2;
        let obj_id1 = 100;
        let obj_id2 = 200;
        let obj_versions1 = vec![(obj_id1, 2), (obj_id2, 2)];
        let obj_versions2 = vec![(obj_id1, 3), (obj_id2, 3)];

        let (_prior_tasks1, current_tasks1) = dependency_controller
            .get_prior_dependency_and_update(task_id1, obj_versions1.clone(), false, false);

        let (prior_tasks2, _current_tasks2) = dependency_controller
            .get_prior_dependency_and_update(task_id2, obj_versions2.clone(), false, false);

        // Each accessed version should have an existing prior notify
        assert_eq!(
            prior_tasks2.len(),
            obj_versions2.len(),
            "Each accessed version should have an existing prior notify"
        );

        // Verify that the prior notifies match the first task's notifies
        assert!(
            prior_tasks2[0].ptr_eq(&current_tasks1[0]),
            "The prior notify should match for the first object"
        );

        assert!(
            prior_tasks2[1].ptr_eq(&current_tasks1[1]),
            "The prior notify should match for the second object"
        );
    }

    #[test]
    fn test_ignore_prior_flag() {
        let dependency_controller = VersionedDependencyController::default();
        let task_id = 1;
        let obj_id = 100;
        let seq_num = 3; // Greater than initial_version

        // First call with ignore_prior=false to set up dependencies
        dependency_controller.get_prior_dependency_and_update(
            task_id,
            vec![(obj_id, seq_num)],
            false,
            false,
        );

        // Second call with ignore_prior=true
        let (prior_tasks, next_tasks) = dependency_controller.get_prior_dependency_and_update(
            task_id + 1,
            vec![(obj_id, seq_num)],
            true, // ignore prior dependencies
            false,
        );

        assert_eq!(
            prior_tasks.len(),
            0,
            "Should have no prior tasks when ignore_prior is true"
        );

        assert_eq!(
            next_tasks.len(),
            1,
            "Should still create next tasks when ignore_prior is true"
        );
    }

    #[test]
    fn test_ignore_next_flag() {
        let dependency_controller = VersionedDependencyController::default();
        let task_id = 1;
        let obj_id = 100;
        let seq_num = 3;

        // Call with ignore_next=true
        let (prior_tasks, next_tasks) = dependency_controller.get_prior_dependency_and_update(
            task_id,
            vec![(obj_id, seq_num)],
            false,
            true, // ignore next dependencies
        );

        assert_eq!(
            prior_tasks.len(),
            1,
            "Should still create prior tasks when ignore_next is true"
        );

        assert_eq!(
            next_tasks.len(),
            0,
            "Should have no next tasks when ignore_next is true"
        );
    }

    #[test]
    fn test_both_flags_true() {
        let dependency_controller = VersionedDependencyController::default();
        let task_id = 1;
        let obj_id = 100;
        let seq_num = 3;

        // Call with both flags set to true
        let (prior_tasks, next_tasks) = dependency_controller.get_prior_dependency_and_update(
            task_id,
            vec![(obj_id, seq_num)],
            true, // ignore prior dependencies
            true, // ignore next dependencies
        );

        assert_eq!(
            prior_tasks.len(),
            0,
            "Should have no prior tasks when ignore_prior is true"
        );

        assert_eq!(
            next_tasks.len(),
            0,
            "Should have no next tasks when ignore_next is true"
        );

        // Verify the entry was not created in the map when both flags are true
        assert!(
            !dependency_controller.has_task_for_object(&obj_id, seq_num),
            "Entry should not be created in the map"
        );
    }

    #[test]
    fn test_initial_version_behavior() {
        let dependency_controller = VersionedDependencyController::default();
        let task_id = 1;
        let obj_id = 100;

        // Use sequence number equal to initial_version (2)
        let seq_num_initial = 2;

        let (prior_tasks, next_tasks) = dependency_controller.get_prior_dependency_and_update(
            task_id,
            vec![(obj_id, seq_num_initial)],
            false,
            false,
        );

        assert_eq!(
            prior_tasks.len(),
            0,
            "Should have no prior tasks when sequence number equals initial_version"
        );

        assert_eq!(
            next_tasks.len(),
            1,
            "Should create next tasks regardless of sequence number"
        );

        // Now use sequence number less than initial_version
        let seq_num_less = 1;

        let (prior_tasks, next_tasks) = dependency_controller.get_prior_dependency_and_update(
            task_id + 1,
            vec![(obj_id, seq_num_less)],
            false,
            false,
        );

        assert_eq!(
            prior_tasks.len(),
            0,
            "Should have no prior tasks when sequence number is less than initial_version"
        );

        assert_eq!(
            next_tasks.len(),
            1,
            "Should create next tasks regardless of sequence number"
        );
    }

    #[test]
    fn test_calculate_next_version() {
        let obj_versions = vec![(1, 5), (2, 10), (3, 3)];

        let next_v = VersionedDependencyController::calculate_next_version(&obj_versions);

        // Should be max(5, 10, 3) + 1 = 11
        assert_eq!(next_v, 11);
    }

    #[test]
    fn test_remove_dependency() {
        let dependency_controller = VersionedDependencyController::default();
        let obj_id = 100;
        let seq_num = 5;

        // Create a dependency
        let (_, _) = dependency_controller.get_prior_dependency_and_update(
            1,
            vec![(obj_id, seq_num)],
            false,
            false,
        );

        assert!(
            dependency_controller.has_task_for_object(&obj_id, seq_num),
            "Task should exist before removal"
        );

        // Remove the dependency
        dependency_controller.remove_dependency(vec![(obj_id, seq_num)]);

        assert!(
            !dependency_controller.has_task_for_object(&obj_id, seq_num),
            "Task should not exist after removal"
        );
    }

    #[test]
    fn test_remove_multiple_dependencies() {
        let dependency_controller = VersionedDependencyController::default();
        let obj_versions = vec![(1, 5), (2, 10)];

        // Create dependencies
        dependency_controller.get_prior_dependency_and_update(
            1,
            obj_versions.clone(),
            false,
            false,
        );

        assert!(dependency_controller.has_task_for_object(&1, 5));
        assert!(dependency_controller.has_task_for_object(&2, 10));

        // Remove all dependencies
        dependency_controller.remove_dependency(obj_versions);

        assert!(!dependency_controller.has_task_for_object(&1, 5));
        assert!(!dependency_controller.has_task_for_object(&2, 10));
    }
}
