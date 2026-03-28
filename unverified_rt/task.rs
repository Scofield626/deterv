use std::collections::HashSet;
use std::future::Future;
use std::sync::Arc;

use tokio::task::JoinHandle;

use super::types::{ObjId, SeqNum, TaskID};
use super::versioned_dependency_controller::VersionedDependencyController;

/// Spawn a task that awaits its prior dependencies, executes `body`, then
/// signals its successors.
///
/// This is the extracted spawn pattern from `remora/src/proxy/core.rs`.
///
/// # Ghost correspondence
///
/// This function implements the same protocol as the verified worker lifecycle
/// in `verified_rt/`. The mapping is:
///
/// | Runtime step                          | Ghost step                                  |
/// |---------------------------------------|---------------------------------------------|
/// | `get_prior_dependency_and_update`     | VDC registration (distributes `WritePermit`)|
/// | `prior_notify.notified().await`       | wait on signals (write permits available)   |
/// | `remove_dependency`                   | (no ghost counterpart — cleanup only)       |
/// | `body().await`                        | (business logic, orthogonal to ghost)       |
/// | `notify.notify_one()`                 | notify successors (transfers write permits) |
///
/// The `remove_dependency` call is a runtime cleanup operation with no
/// ghost-model counterpart.
///
/// The commit-before-signal ordering is structurally enforced: `body().await`
/// completes before the `notify_one()` loop runs, because they are sequential
/// statements in the same `async` block. In the ghost model this is enforced
/// by `WritePermit` linearity — successors cannot proceed until the
/// predecessor's commit advances the per-object version.
///
/// The modeled protocol covers normal completion only: successors are signaled
/// only after `body().await` completes.
///
/// # Task ID uniqueness
///
/// Each `task_id` must be unique across all `spawn_task` calls sharing
/// the same `controller`.  Use
/// [`VersionedDependencyController::next_task_id`] to obtain guaranteed-
/// unique IDs.  In debug builds, duplicate IDs trigger a panic inside
/// `get_prior_dependency_and_update`.
///
/// # External preconditions (not enforced by this function)
///
/// - **Version consistency**: The `obj_versions` must reflect the versions
///   obtained from the controller's registration protocol (i.e., from a
///   prior `get_prior_dependency_and_update` for the same objects).
pub fn spawn_task<F, Fut, T>(
    controller: Arc<VersionedDependencyController>,
    obj_versions: Vec<(ObjId, SeqNum)>,
    task_id: TaskID,
    body: F,
) -> JoinHandle<T>
where
    F: FnOnce() -> Fut + Send + 'static,
    Fut: Future<Output = T> + Send,
    T: Send + 'static,
{
    // Deduplicate obj_versions by ObjId up front so that remove_dependency
    // only removes the same keys that get_prior_dependency_and_update
    // registered.  Without this, duplicate ObjIds with different SeqNums
    // (e.g. [(obj,2),(obj,3)]) would cause remove_dependency to delete
    // slots it never awaited — including the task's own next slot —
    // leading to successor deadlocks.
    let mut seen_objs: HashSet<ObjId> = HashSet::with_capacity(obj_versions.len());
    let deduped: Vec<(ObjId, SeqNum)> = obj_versions
        .into_iter()
        .filter(|(obj, _)| seen_objs.insert(*obj))
        .collect();

    // Ghost: VDC registration (distributes WritePermit tokens)
    let (prior_handles, next_handles) =
        controller.get_prior_dependency_and_update(task_id, deduped.clone(), false, false);

    tokio::spawn(async move {
        // Ghost: wait on signals (write permits become available)
        for prior_notify in prior_handles {
            prior_notify.notified().await;
        }
        // Cleanup only — no ghost counterpart
        controller.remove_dependency(deduped);

        // Ghost: business logic (orthogonal to ghost state)
        // Ghost: commit_effects_concurrent(store, permits)
        let value = body().await;

        // Ghost: notify successors (transfers write permits)
        for notify in next_handles {
            notify.notify_one();
        }

        value
    })
}
