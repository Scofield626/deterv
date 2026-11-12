//! Standalone deterministic runtime lifecycle. No Verus or existing runtime integration.
#![forbid(unsafe_code)]

mod lifecycle;
mod local;
mod planner;
mod remote;
mod store;
pub mod vdp;

use lifecycle::Worker;
pub use lifecycle::{AssignedTask, Completion, DeterTask, TaskHandle, TaskView};
pub use local::Local;
pub use planner::{Dependency, InvocationId, Planner, TaskPlan};
pub use remote::Remote;
use std::sync::Arc;
pub use store::{CommitStore, MemoryStore, TransferStore};
use tokio::task::JoinHandle;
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
    UndeclaredAccess(ObjId),
    TaskFailed(String),
}

/// One planner fixes the order and placement; every worker runs its tasks through one
/// `run_task`. A backend is only the type `D`: how an input becomes ready at a worker.
pub struct DeterRt<S: CommitStore, D: VersionedDependencyPassing> {
    run: u64,
    workers: Vec<Arc<Worker<S, D>>>,
    handlers: Vec<JoinHandle<()>>,
}

impl<S: CommitStore, D: VersionedDependencyPassing> DeterRt<S, D> {
    /// Move the invocation into its chosen worker's `run_task` exactly once.
    pub fn dispatch<T: DeterTask<Value = S::Value>>(
        &self,
        job: AssignedTask<T>,
    ) -> Result<TaskHandle<T>, Error> {
        if job.plan.invocation.run != self.run {
            return Err(Error::WrongRuntime);
        }
        let worker = self.workers[job.plan.worker].clone();
        Ok(TaskHandle(tokio::spawn(async move {
            worker.run_task(job).await
        })))
    }
}

impl<S: CommitStore, D: VersionedDependencyPassing> Drop for DeterRt<S, D> {
    fn drop(&mut self) {
        // Drop only after joining dispatched work. Aborting a receiver also drops its JoinSet.
        for handler in &self.handlers {
            handler.abort();
        }
    }
}
