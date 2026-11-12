//! Standalone deterministic runtime lifecycle. No Verus or existing runtime integration.
#![forbid(unsafe_code)]

mod lifecycle;
mod local;
mod planner;
mod remote;
mod store;
pub mod vdp;

pub use lifecycle::{
    AssignedTask, CommittedTask, Completion, DeterTask, ExecutedTask, ReadyTask, TaskHandle,
    TaskView, Worker,
};
pub use local::Local;
pub use planner::{Dependency, InvocationId, Planner, TaskPlan};
pub use remote::Remote;
use std::future::Future;
pub use store::{CommitStore, MemoryStore, TransferStore};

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
    VersionExhausted(ObjId),
    TaskIdExhausted,
    WrongRuntime,
    WrongWorker,
    UndeclaredAccess(ObjId),
    TaskFailed(String),
}

impl std::fmt::Display for Error {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "{self:?}")
    }
}

impl std::error::Error for Error {}

/// One planner fixes the order and placement; workers independently execute assigned jobs.
///
/// Stages consume their input. An assigned invocation is not cloneable, and only publication
/// can construct a completion. This API models failure-free execution, not retry or recovery.
pub trait DeterRt<T: DeterTask>: Send + Sync + 'static {
    type Planner;
    type Worker: Send + Sync + 'static;
    type Store: CommitStore<Value = T::Value>;
    type Handle: Send;

    fn worker_id(worker: &Self::Worker) -> WorkerId;
    fn handle_plan(handle: &Self::Handle) -> &TaskPlan;

    /// Assign predecessor and successor versions, without starting execution.
    fn register(
        planner: &mut Self::Planner,
        task: T,
        worker: WorkerId,
    ) -> Result<AssignedTask<T>, Error>;

    /// Move the invocation into its chosen worker's execution path exactly once.
    fn dispatch(&self, job: AssignedTask<T>) -> Result<Self::Handle, Error>;

    /// Wait until all inputs are installed and exclusively usable here.
    fn acquire(
        worker: &Self::Worker,
        job: AssignedTask<T>,
    ) -> impl Future<Output = Result<ReadyTask<Self::Store, T>, Error>> + Send;

    /// Apply writes, then advance every declared object's version by one, including readers.
    fn commit(
        worker: &Self::Worker,
        executed: ExecutedTask<Self::Store, T>,
    ) -> Result<CommittedTask<Self::Store, T>, Error>;

    /// Signal all successors and relinquish this invocation's access to the store.
    fn publish(
        worker: &Self::Worker,
        committed: CommittedTask<Self::Store, T>,
    ) -> Result<Completion<T::Output>, Error>;

    fn join(
        &self,
        handle: Self::Handle,
    ) -> impl Future<Output = Result<Completion<T::Output>, Error>> + Send;
}
