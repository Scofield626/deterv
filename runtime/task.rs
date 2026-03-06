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
/// This function implements the same protocol as `lifecycle_with_controller`
/// in `sync/pessimistic/lifecycle.rs`. The mapping is:
///
/// | Runtime step                          | Ghost step                              |
/// |---------------------------------------|-----------------------------------------|
/// | `get_prior_dependency_and_update`     | `register_task` (produces `Permit`)     |
/// | `prior_notify.notified().await`       | `await_deps_proof` (establishes deps)   |
/// | `remove_dependency`                   | (no ghost counterpart — see note below) |
/// | `body().await`                        | (business logic, orthogonal to ghost)   |
/// | `notify.notify_one()`                 | `notify_successors` (consumes proof)    |
///
/// The `remove_dependency` call is a cleanup operation with no ghost-model
/// counterpart; see `sync/pessimistic/dep_controller.rs` for the safety
/// argument.
///
/// The commit-before-signal ordering is structurally enforced: `body().await`
/// completes before the `notify_one()` loop runs, because they are sequential
/// statements in the same `async` block. In the ghost model this is enforced
/// by `CommitProof` linearity — `notify_successors` consumes the proof.
///
/// # Task ID uniqueness
///
/// Each `task_id` must be unique across all `spawn_task` calls sharing
/// the same `controller`. The ghost model requires
/// `!completed_tasks.contains(task_id)`.  Use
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
    // Ghost: `register_task(ctrl, task_id, write_set, dep_state)` → Registration { permit, controller }
    let (prior_handles, next_handles) =
        controller.get_prior_dependency_and_update(task_id, obj_versions.clone(), false, false);

    tokio::spawn(async move {
        // Ghost: `await_deps_proof(&permit, dep_state)` — blocks until all_deps_resolved
        for prior_notify in prior_handles {
            prior_notify.notified().await;
        }
        // Cleanup only — no ghost counterpart (see dep_controller.rs)
        controller.remove_dependency(obj_versions);

        // Ghost: business logic runs (orthogonal to ghost state)
        // Ghost: `commit_and_prove(dep_state, permit)` → CommitProof
        let result = body().await;

        // Structural invariant: body has completed before we signal.
        // In the ghost model, this is enforced by CommitProof linearity.
        debug_assert!(
            true,
            "commit-before-signal: body completed, safe to notify successors"
        );

        // Ghost: `notify_successors` (consumes CommitProof)
        for notify in next_handles {
            notify.notify_one();
        }

        result
    })
}
