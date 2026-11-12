//! Standalone deterministic runtime lifecycle. No Verus or existing runtime integration.
#![forbid(unsafe_code)]

mod lifecycle;
mod local;
mod planner;
mod remote;
mod store;
pub mod vdp;

pub use lifecycle::{AssignedTask, Completion, DeterTask, TaskHandle, TaskView, Worker};
pub use local::Local;
pub use planner::{Dependency, InvocationId, Planner, TaskPlan};
pub use remote::Remote;
use std::future::Future;
use std::sync::Arc;
pub use store::{CommitStore, MemoryStore, TransferStore};
use vdp::VersionedDependencyPassing;

pub type ObjId = u64;
pub type WorkerId = usize;
pub const INITIAL_VERSION: u64 = 2;

/// Global dependency name; readiness for this name is local to a worker.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct ObjectVersion {
    pub object: ObjId,
    pub version: u64,
}

#[derive(Debug, PartialEq, Eq)]
pub enum Error {
    UnknownWorker(WorkerId),
    UnknownObject(ObjId),
    DuplicateObject(ObjId),
    WrongRuntime,
    WrongWorker,
    UndeclaredAccess(ObjId),
    TaskFailed(String),
}

/// One planner fixes the order and placement; every worker runs its tasks through `run_task`.
/// A backend chooses only `Vdp`: how an input becomes ready at a worker.
pub trait DeterRt<T: DeterTask>: 'static {
    type Store: CommitStore<Value = T::Value>;
    type Vdp: VersionedDependencyPassing;

    fn workers(&self) -> &[Arc<Worker<Self::Store, Self::Vdp>>];

    /// Assign predecessor and successor versions, without starting execution.
    fn register(
        planner: &mut Planner,
        task: T,
        worker: WorkerId,
    ) -> Result<AssignedTask<T>, Error> {
        planner.register(task, worker)
    }

    /// Move the invocation into its chosen worker's `run_task` exactly once.
    fn dispatch(&self, job: AssignedTask<T>) -> Result<TaskHandle<T>, Error> {
        let plan = job.plan.clone();
        let worker = self.workers().get(plan.worker).ok_or(Error::WrongRuntime)?;
        worker.check_plan(&plan)?;
        let worker = worker.clone();
        let task = tokio::spawn(async move { Self::run_task(&worker, job).await });
        Ok(TaskHandle { plan, task })
    }

    /// The worker path shared by every backend: wait for the inputs, run and commit the body,
    /// then signal the successors. A rejected body commits no writes; its successors proceed.
    fn run_task(
        worker: &Worker<Self::Store, Self::Vdp>,
        job: AssignedTask<T>,
    ) -> impl Future<Output = Result<Completion<T::Output>, Error>> + Send {
        async move {
            worker.check_plan(&job.plan)?;
            worker.await_deps(&job.plan).await;
            let output = worker.run(&job.plan, &job.task);
            worker.signal(&job.plan);
            Ok(Completion {
                plan: job.plan,
                output: output?,
            })
        }
    }

    fn join(
        &self,
        handle: TaskHandle<T>,
    ) -> impl Future<Output = Result<Completion<T::Output>, Error>> + Send {
        let worker = self.workers().get(handle.plan.worker);
        let checked = worker
            .ok_or(Error::WrongRuntime)
            .and_then(|w| w.check_plan(&handle.plan));
        async move {
            checked?;
            handle
                .task
                .await
                .map_err(|e| Error::TaskFailed(e.to_string()))?
        }
    }
}
