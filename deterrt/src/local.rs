use crate::lifecycle::Worker;
use crate::planner::{Placement, Planner};
use crate::task::{DeterTask, TaskHandle};
use crate::vdp::LocalVdp;
use crate::{CommitStore, DeterRt, Error};
use std::sync::Arc;
use tokio::sync::oneshot;

/// One worker with one store. An input is ready once its producer signals.
pub struct Local<S> {
    planner: Planner,
    worker: Arc<Worker<S, LocalVdp>>,
}

impl<S: CommitStore> Local<S> {
    pub fn new(store: Arc<S>) -> Self {
        let worker = Arc::new(Worker {
            store,
            vdp: LocalVdp::default(),
        });
        Self {
            planner: Planner::new(1, Placement::RoundRobin),
            worker,
        }
    }
}

impl<S: CommitStore<Value = T::Value>, T: DeterTask> DeterRt<T> for Local<S> {
    /// Spawn the task on Tokio.
    fn dispatch(&mut self, task: T) -> Result<TaskHandle<T>, Error> {
        let plan = self.planner.register(task.accesses())?;
        let (done, completion) = oneshot::channel();
        let worker = self.worker.clone();
        tokio::spawn(async move { done.send(worker.run_task(plan, task).await) });
        Ok(TaskHandle(completion))
    }
}
