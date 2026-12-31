use crate::planner::Planner;
use crate::task::{DeterTask, TaskHandle, TaskPlan};
use crate::vdp::LocalVdp;
use crate::{CommitStore, DeterRt, Error, Node, Worker};
use std::sync::Arc;
use tokio::sync::oneshot;

/// One worker with one store. An input is ready once its producer signals.
pub struct Local<S> {
    planner: Planner,
    worker: Arc<Node<S, LocalVdp>>,
}

impl<S: CommitStore> Local<S> {
    pub fn new(store: Arc<S>) -> Self {
        let vdp = LocalVdp::default();
        Self {
            planner: Planner::default(),
            worker: Arc::new(Node { store, vdp }),
        }
    }
}

impl<S: CommitStore<Value = T::Value>, T: DeterTask> DeterRt<T> for Local<S> {
    type Worker = Node<S, LocalVdp>;

    fn assign_versions(&mut self, task: &T) -> Result<Arc<TaskPlan>, Error> {
        self.planner.assign_versions(task.accesses()).map(Arc::new)
    }

    /// Spawn the task on Tokio.
    fn send(&mut self, plan: Arc<TaskPlan>, task: T) -> TaskHandle<T> {
        self.planner.send(&plan);
        let (done, completion) = oneshot::channel();
        let worker = self.worker.clone();
        tokio::spawn(async move { done.send(worker.run_task(plan, task).await) });
        TaskHandle(completion)
    }
}
