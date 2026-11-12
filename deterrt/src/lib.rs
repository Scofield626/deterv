//! Standalone deterministic runtime lifecycle. No Verus or existing runtime integration.
//!
//! `DeterRt` lists the steps of one task, in order. `Local` and `Remote` differ in `dispatch`
//! (how a task reaches its worker) and in `Vdp` (how an input becomes ready there).
#![forbid(unsafe_code)]

mod local;
mod planner;
mod remote;
mod store;
mod task;
pub mod vdp;

use futures_util::future::join_all;
pub use local::Local;
pub use planner::Placement;
pub use remote::Remote;
use std::future::Future;
use std::sync::Arc;
pub use store::{CommitStore, MemoryStore};
pub use task::{Completion, Dependency, DeterTask, TaskHandle, TaskPlan, TaskView};
use vdp::VersionedDependencyPassing;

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

/// The life of one task. The dispatcher runs steps 1 and 2, the task's worker runs steps 3
/// to 5, and the caller runs step 6. A backend writes `assign_versions` and `dispatch` and
/// names its `Vdp`; the other steps are the same for every backend.
pub trait DeterRt<T: DeterTask> {
    /// How an input becomes ready at a worker.
    type Vdp: VersionedDependencyPassing;

    /// Step 1. Give the task the next log position, an input and an output version for each
    /// declared object, and a worker.
    fn assign_versions(&mut self, task: &T) -> Result<Arc<TaskPlan>, Error>;

    /// Step 2. Assign versions and send the task to its worker, which runs `run_task`. Both
    /// happen in this one call, so tasks are sent in log order: the order of `dispatch` calls.
    fn dispatch(&mut self, task: T) -> Result<TaskHandle<T>, Error>;

    /// Step 3. Wait until the worker's store holds every input version. Every wait starts
    /// before any is awaited, so remote inputs are requested together.
    fn await_deps(vdp: &Self::Vdp, plan: &TaskPlan) -> impl Future<Output = ()> {
        async move {
            join_all(plan.dependencies.iter().map(|dep| vdp.wait(dep.input))).await;
        }
    }

    /// Step 4. Read every input, run the body on them, and commit every declared object at its
    /// output version. An object the body does not write keeps its value.
    fn run<S: CommitStore<Value = T::Value>>(
        store: &S,
        plan: &Arc<TaskPlan>,
        task: &T,
    ) -> Result<Completion<T>, Error> {
        let mut objects = Vec::with_capacity(plan.dependencies.len());
        for dep in &plan.dependencies {
            let (version, value) = store.read(dep.input.object);
            if version != dep.input.version {
                return Err(Error::MissingInput(dep.input));
            }
            objects.push((dep.output, value));
        }
        let (output, writes) = task.execute(&TaskView(&objects));
        let deps = &plan.dependencies;
        let slot = |object| deps.iter().position(|dep| dep.input.object == object);
        if let Some(&(object, _)) = writes.iter().find(|(object, _)| slot(*object).is_none()) {
            // Commit the inputs unchanged, so that successors find their versions.
            store.commit(&objects);
            return Err(Error::UndeclaredAccess(object));
        }
        for (object, value) in writes {
            objects[slot(object).unwrap()].1 = Some(value);
        }
        store.commit(&objects);
        Ok(Completion {
            plan: plan.clone(),
            output,
            new_state: objects,
        })
    }

    /// Step 5. Signal every output version. No store access follows the first signal: a
    /// consumer or a transfer can take over at once.
    fn signal(vdp: &Self::Vdp, plan: &TaskPlan) {
        for dep in &plan.dependencies {
            vdp.signal(dep.output);
        }
    }

    /// Steps 3 to 5 in order: what a worker does with a dispatched task. A task that fails
    /// in `run` still signals.
    fn run_task<S: CommitStore<Value = T::Value>>(
        store: &S,
        vdp: &Self::Vdp,
        plan: Arc<TaskPlan>,
        task: T,
    ) -> impl Future<Output = Result<Completion<T>, Error>> {
        async move {
            Self::await_deps(vdp, &plan).await;
            let completion = Self::run(store, &plan, &task);
            Self::signal(vdp, &plan);
            completion
        }
    }

    /// Step 6. Wait for the task's completion.
    fn join(&self, handle: TaskHandle<T>) -> impl Future<Output = Result<Completion<T>, Error>> {
        async move { handle.0.await.map_err(|_| Error::TaskFailed)? }
    }
}
