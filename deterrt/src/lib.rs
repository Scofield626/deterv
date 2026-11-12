//! Standalone deterministic runtime lifecycle. No Verus or existing runtime integration.
//!
//! `Local` and `Remote` differ in how a task reaches its worker (`dispatch`) and in how an
//! input becomes ready there (their VDP). Every worker runs a task through the same private
//! `run_task`.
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
pub use task::{Completion, Dependency, DeterTask, TaskHandle, TaskPlan, TaskView};

pub type ObjId = u64;
pub type WorkerId = usize;
/// Every object's version before its first access; never waited for.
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
    /// The task panicked or its runtime shut down before it completed.
    TaskFailed,
}

/// A runtime that takes tasks in log order.
pub trait DeterRt<T: DeterTask> {
    /// Append the task to the log and send it to a worker. Tasks are sent in log order: the
    /// order of `dispatch` calls.
    fn dispatch(&mut self, task: T) -> Result<TaskHandle<T>, Error>;
}
