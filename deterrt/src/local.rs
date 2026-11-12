use crate::lifecycle::dispatch;
use crate::store::ResidentStore;
use crate::vdp::{LocalVdp, VersionedDependencyPassing};
use crate::{
    AssignedTask, CommitStore, CommittedTask, Completion, DeterRt, DeterTask, Error, ExecutedTask,
    ObjId, ObjectVersion, Planner, ReadyTask, TaskHandle, TaskPlan, Worker, WorkerId,
    INITIAL_VERSION,
};
use std::sync::Arc;

pub struct Local<S: CommitStore> {
    worker: Arc<Worker<S, LocalVdp>>,
}

impl<S: CommitStore> Local<S> {
    /// The supplied store is owned by worker 0. Objects may initially be absent.
    pub fn new(store: S, objects: &[ObjId]) -> Result<(Self, Planner), Error> {
        let owners: Vec<_> = objects.iter().map(|&object| (object, 0)).collect();
        let planner = Planner::new(1, &owners)?;
        let initial: Vec<_> = objects
            .iter()
            .map(|&object| ObjectVersion {
                object,
                version: INITIAL_VERSION,
            })
            .collect();
        let resident = Arc::new(ResidentStore::new(store, initial.iter().copied()));
        let dependencies = LocalVdp::default();
        for d in initial {
            dependencies.signal(d);
        }
        let worker = Arc::new(Worker {
            id: 0,
            run: planner.run,
            resident,
            dependencies,
        });
        Ok((Self { worker }, planner))
    }

    pub fn worker(&self) -> &Worker<S, LocalVdp> {
        &self.worker
    }
}

impl<S, T> DeterRt<T> for Local<S>
where
    S: CommitStore<Value = T::Value>,
    T: DeterTask,
{
    type Planner = Planner;
    type Worker = Worker<S, LocalVdp>;
    type Store = S;
    type Handle = TaskHandle<T>;

    fn worker_id(worker: &Self::Worker) -> WorkerId {
        worker.id
    }
    fn handle_plan(handle: &Self::Handle) -> &TaskPlan {
        handle.plan()
    }
    fn register(
        planner: &mut Planner,
        task: T,
        worker: WorkerId,
    ) -> Result<AssignedTask<T>, Error> {
        planner.register(task, worker)
    }
    fn dispatch(&self, job: AssignedTask<T>) -> Result<Self::Handle, Error> {
        self.worker.check_plan(job.plan())?;
        Ok(dispatch::<Self, T>(self.worker.clone(), job))
    }
    async fn acquire(
        worker: &Self::Worker,
        job: AssignedTask<T>,
    ) -> Result<ReadyTask<S, T>, Error> {
        worker.acquire(job).await
    }
    fn commit(
        worker: &Self::Worker,
        executed: ExecutedTask<S, T>,
    ) -> Result<CommittedTask<S, T>, Error> {
        worker.commit(executed)
    }
    fn publish(
        worker: &Self::Worker,
        committed: CommittedTask<S, T>,
    ) -> Result<Completion<T::Output>, Error> {
        worker.publish(committed)
    }
    async fn join(&self, handle: Self::Handle) -> Result<Completion<T::Output>, Error> {
        handle.join(self.worker.run).await
    }
}
