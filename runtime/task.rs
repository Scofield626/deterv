use std::future::Future;
use std::sync::Arc;

use tokio::sync::Notify;
use tokio::task::JoinHandle;

use super::types::{ObjId, SeqNum, TaskID};
use super::versioned_dependency_controller::VersionedDependencyController;

/// RAII guard: calls `notify_one()` on all handles when dropped.
///
/// Used in `spawn_task` to guarantee that successor tasks are always
/// unblocked, even when `body().await` panics.  Rust's drop guarantee
/// (locals are dropped in reverse order, including on unwind) means this
/// fires on both normal exit and panic.
///
/// Ghost correspondence: `notify_successors` in the ghost model is modeled
/// here as a drop rather than an explicit loop so that the signal is
/// delivered regardless of how the async block exits.
struct NotifyOnDrop(Vec<Arc<Notify>>);

impl Drop for NotifyOnDrop {
    fn drop(&mut self) {
        for notify in self.0.drain(..) {
            notify.notify_one();
        }
    }
}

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

        // Ghost: `notify_successors` (consumes CommitProof).
        // Using a drop guard instead of an explicit loop so that successors
        // are notified even when `body().await` panics.  Rust's drop
        // guarantee fires this before the panic propagates out of the task.
        // Commit-before-signal ordering is still structurally enforced:
        // `body().await` completes (or unwinds) before `_guard` drops,
        // because locals are dropped after the expression they guard.
        let _guard = NotifyOnDrop(next_handles);

        // Ghost: business logic runs (orthogonal to ghost state)
        // Ghost: `commit_and_prove(dep_state, permit)` → CommitProof
        body().await
    })
}
