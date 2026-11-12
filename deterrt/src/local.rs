use crate::planner::{Placement, Planner};
use crate::task::{DeterTask, TaskHandle, TaskPlan};
use crate::vdp::LocalVdp;
use crate::{CommitStore, DeterRt, Error};
use std::sync::Arc;
use tokio::sync::oneshot;

/// One worker with one store. An input is ready once its producer signals.
pub struct Local<S> {
    planner: Planner,
    store: Arc<S>,
    vdp: Arc<LocalVdp>,
}

impl<S: CommitStore> Local<S> {
    pub fn new(store: Arc<S>) -> Self {
        Self {
            planner: Planner::new(1, Placement::RoundRobin),
            store,
            vdp: Arc::default(),
        }
    }
}

impl<S: CommitStore<Value = T::Value>, T: DeterTask> DeterRt<T> for Local<S> {
    type Vdp = LocalVdp;

    fn assign_versions(&mut self, task: &T) -> Result<Arc<TaskPlan>, Error> {
        self.planner.assign_versions(task.accesses())
    }

    /// Spawn the task on Tokio.
    fn dispatch(&mut self, task: T) -> Result<TaskHandle<T>, Error> {
        let plan = self.assign_versions(&task)?;
        let (done, completion) = oneshot::channel();
        let (store, vdp) = (self.store.clone(), self.vdp.clone());
        tokio::spawn(async move { done.send(Self::run_task(&*store, &vdp, plan, task).await) });
        Ok(TaskHandle(completion))
    }
}
