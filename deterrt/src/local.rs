use crate::planner::Planner;
use crate::task::{Assigned, DeterTask, TaskHandle, TaskPlanStaged};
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

    fn assign_versions(&mut self, task: &T) -> Result<TaskPlanStaged<Assigned>, Error> {
        let plan = self.planner.assign_versions(task.accesses())?;
        Ok(TaskPlanStaged::new(plan))
    }

    /// Spawn the task on Tokio.
    fn send(&mut self, plan: TaskPlanStaged<Assigned>, task: T) -> TaskHandle<T> {
        let plan = self.planner.send(plan);
        let (done, completion) = oneshot::channel();
        let worker = self.worker.clone();
        tokio::spawn(async move { done.send(worker.run_task(plan, task).await) });
        TaskHandle(completion)
    }
}
