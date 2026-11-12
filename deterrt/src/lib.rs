//! Standalone deterministic runtime lifecycle. No Verus or existing runtime integration.
#![forbid(unsafe_code)]

mod lifecycle;
mod local;
mod planner;
mod remote;
mod store;
mod task;
pub mod vdp;

pub use local::Local;
pub use planner::Planner;
pub use remote::Remote;
pub use store::{CommitStore, MemoryStore, TransferStore};
pub use task::{
    AssignedTask, Completion, Dependency, DeterTask, InvocationId, TaskHandle, TaskPlan, TaskView,
};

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
    UndeclaredAccess(ObjId),
    TaskFailed(String),
}

/// One planner fixes the order and placement, and every worker runs a task through the same
/// private `run_task`. A backend chooses how a task reaches its worker (`dispatch`) and how an
/// input becomes ready there (its VDP).
pub trait DeterRt<T: DeterTask> {
    /// Send the task to its chosen worker, which runs it exactly once. The task must come
    /// from this runtime's planner.
    fn dispatch(&self, job: AssignedTask<T>) -> TaskHandle<T>;
}
