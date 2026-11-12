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
pub use planner::Placement;
pub use remote::Remote;
pub use store::{CommitStore, MemoryStore};
pub use task::{Completion, Dependency, DeterTask, InvocationId, TaskHandle, TaskPlan, TaskView};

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
    /// The task declares this object twice.
    DuplicateObject(ObjId),
    /// The worker's store does not hold this input at its assigned version; the body did not
    /// run.
    MissingInput(ObjectVersion),
    /// The body returned a write to an object it did not declare; none of its writes apply.
    UndeclaredAccess(ObjId),
    TaskFailed(String),
}

/// The runtime's planner fixes the log order, versions, and placement, and every worker runs
/// a task through the same private `run_task`. A backend chooses how a task reaches its worker
/// (`dispatch`) and how an input becomes ready there (its VDP).
pub trait DeterRt<T: DeterTask> {
    /// Append the task to the log and send it to the worker its planner chooses. Tasks are
    /// sent in log order: the order of `dispatch` calls.
    fn dispatch(&mut self, task: T) -> Result<TaskHandle<T>, Error>;
}
