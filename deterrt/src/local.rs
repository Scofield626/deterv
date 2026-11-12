use crate::lifecycle::Worker;
use crate::task::{AssignedTask, DeterTask, TaskHandle};
use crate::vdp::LocalVdp;
use crate::{CommitStore, DeterRt, Error, ObjId, Planner};
use std::sync::Arc;
use tokio::sync::oneshot;

/// One store shared by executor threads. An input is ready once its producer signals.
pub struct Local<S: CommitStore> {
    worker: Arc<Worker<S, LocalVdp>>,
}

impl<S: CommitStore> Local<S> {
    /// The supplied store is owned by worker 0. Objects may initially be absent.
    pub fn new(store: S, objects: &[ObjId]) -> Result<(Self, Planner), Error> {
        let owners: Vec<_> = objects.iter().map(|&object| (object, 0)).collect();
        let planner = Planner::new(1, &owners)?;
        let worker = Arc::new(Worker {
            store: Arc::new(store),
            vdp: LocalVdp::initial(objects),
        });
        Ok((Self { worker }, planner))
    }
}

impl<S: CommitStore<Value = T::Value>, T: DeterTask> DeterRt<T> for Local<S> {
    /// Spawn the task on the executor threads.
    fn dispatch(&self, job: AssignedTask<T>) -> TaskHandle<T> {
        let (done, completion) = oneshot::channel();
        self.worker.clone().spawn(job, done);
        TaskHandle(completion)
    }
}
