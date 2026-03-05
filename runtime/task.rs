use std::future::Future;
use std::sync::Arc;

use tokio::task::JoinHandle;

use super::types::{ObjId, SeqNum, TaskID};
use super::versioned_dependency_controller::VersionedDependencyController;

/// Spawn a task that awaits its prior dependencies, executes `body`, then
/// signals its successors.
///
/// This is the extracted spawn pattern from `remora/src/proxy/core.rs`.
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
    let (prior_handles, next_handles) =
        controller.get_prior_dependency_and_update(task_id, obj_versions.clone(), false, false);

    tokio::spawn(async move {
        // 1. Await all prior dependencies
        for prior_notify in prior_handles {
            prior_notify.notified().await;
        }
        controller.remove_dependency(obj_versions);

        // 2. Execute task body
        let result = body().await;

        // 3. Signal successors
        for notify in next_handles {
            notify.notify_one();
        }

        result
    })
}
