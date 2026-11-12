use crate::lifecycle::Worker;
use crate::planner::{Placement, Planner};
use crate::task::{DeterTask, TaskHandle};
use crate::vdp::LocalVdp;
use crate::{CommitStore, DeterRt, Error};
use std::sync::Arc;
use tokio::sync::oneshot;

/// One store shared by executor threads. An input is ready once its producer signals.
pub struct Local<S: CommitStore> {
    planner: Planner,
    worker: Arc<Worker<S, LocalVdp>>,
}

impl<S: CommitStore> Local<S> {
    pub fn new(store: S) -> Self {
        let worker = Arc::new(Worker {
            store: Arc::new(store),
            vdp: LocalVdp::default(),
        });
        Self {
            planner: Planner::new(1, Placement::RoundRobin),
            worker,
        }
    }
}

impl<S: CommitStore<Value = T::Value>, T: DeterTask> DeterRt<T> for Local<S> {
    /// Spawn the task on the executor threads.
    fn dispatch(&mut self, task: T) -> Result<TaskHandle<T>, Error> {
        let job = self.planner.register(task)?;
        let (done, completion) = oneshot::channel();
        self.worker.clone().spawn(job, done);
        Ok(TaskHandle(completion))
    }
}
