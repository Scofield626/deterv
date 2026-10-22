use std::future::Future;

use tokio::task::JoinHandle;

use super::types::{ObjId, SeqNum, TaskID};
use super::versioned_dependency_controller::{dedup_obj_versions, VersionedDependencyController};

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
/// | `get_prior_dependency_and_update`     | VDC registration (distributes `Permit`)|
/// | `prior_notify.notified().await`       | wait on signals (permits available)   |
/// | `body().await`                        | (business logic, orthogonal to ghost)       |
/// | `notify.notify_one()`                 | notify successors (transfers permits) |
///
/// The commit-before-signal ordering is structurally enforced: `body().await`
/// completes before the `notify_one()` loop runs, because they are sequential
/// statements in the same `async` block. In the ghost model this is enforced
/// by `Permit` linearity — successors cannot proceed until the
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
/// # Panics
///
/// Panics if an object's versions are not registered consecutively and in
/// order: each version after the initial one must follow its predecessor's
/// registration.
pub fn spawn_task<F, Fut, T>(
    controller: &mut VersionedDependencyController,
    obj_versions: Vec<(ObjId, SeqNum)>,
    task_id: TaskID,
    body: F,
) -> JoinHandle<T>
where
    F: FnOnce() -> Fut + Send + 'static,
    Fut: Future<Output = T> + Send,
    T: Send + 'static,
{
    // Deduplicate obj_versions by ObjId up front. Without this, duplicate
    // ObjIds with different SeqNums (e.g. [(obj,2),(obj,3)]) would make the
    // task claim its own next handoff and wait on it forever.
    let deduped = dedup_obj_versions(obj_versions);

    // Ghost: VDC registration (distributes Permit tokens)
    let (prior_handles, next_handles) =
        controller.get_prior_dependency_and_update_unique(task_id, &deduped, false, false);

    tokio::spawn(async move {
        // Ghost: wait on signals (permits become available)
        for prior_notify in prior_handles {
            prior_notify.notified().await;
        }
        // Ghost: business logic (orthogonal to ghost state)
        // Ghost: commit_effects(store, permits)
        let value = body().await;

        // Ghost: notify successors (transfers permits)
        for notify in next_handles {
            notify.notify_one();
        }

        value
    })
}
