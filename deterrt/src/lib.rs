//! Standalone deterministic runtime lifecycle. No Verus or existing runtime integration.
//!
//! `DeterRt` and `Worker` list the steps of one task, in order. `Local` and `Remote` differ
//! in `DeterRt::send` (how a task reaches its worker) and in `Worker::Vdp` (how an input
//! becomes ready there).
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
pub use task::{
    Assigned, Committed, Completion, Dependency, DeterTask, Ready, Sent, TaskExecutionPlan,
    TaskHandle, TaskPlan, TaskView,
};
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

/// A runtime, as its caller sees it: it puts tasks in the log and sends each to a worker.
pub trait DeterRt<T: DeterTask> {
    /// The workers that tasks are sent to.
    type Worker: Worker<T>;

    /// Step 1. Give the task the next log position, an input and an output version for each
    /// declared object, and a worker.
    fn assign_versions(&mut self, task: &T) -> Result<TaskExecutionPlan<Assigned>, Error>;

    /// Step 2. Send the task to the plan's worker, which runs `Worker::run_task`. Panics if
    /// an earlier plan was not sent yet.
    fn send(&mut self, plan: TaskExecutionPlan<Assigned>, task: T) -> TaskHandle<T>;

    /// Steps 1 and 2 in order, so tasks are sent in log order: the order of `dispatch` calls.
    fn dispatch(&mut self, task: T) -> Result<TaskHandle<T>, Error> {
        let plan = self.assign_versions(&task)?;
        Ok(self.send(plan, task))
    }

    /// Step 6. Wait for the task's completion.
    fn join(&self, handle: TaskHandle<T>) -> impl Future<Output = Result<Completion<T>, Error>> {
        async move { handle.0.await.map_err(|_| Error::TaskFailed)? }
    }
}

/// A store, the VDP that says when its objects are ready there, and what it does with a task
/// that was sent to it.
pub trait Worker<T: DeterTask> {
    type Store: CommitStore<Value = T::Value>;
    type Vdp: VersionedDependencyPassing;
    fn store(&self) -> &Self::Store;
    fn vdp(&self) -> &Self::Vdp;

    /// Step 3. Wait until the store holds every input version. Every wait starts before any
    /// is awaited, so remote inputs are requested together.
    fn await_deps(
        &self,
        plan: TaskExecutionPlan<Sent>,
    ) -> impl Future<Output = TaskExecutionPlan<Ready>> {
        async move {
            let inputs = plan.dependencies.iter().map(|dep| dep.input);
            join_all(inputs.map(|input| self.vdp().wait(input))).await;
            plan.next()
        }
    }

    /// Step 4. Read every input, run the body on them, and commit every declared object at its
    /// output version. An object the body does not write keeps its value.
    fn run(
        &self,
        plan: TaskExecutionPlan<Ready>,
        task: &T,
    ) -> (TaskExecutionPlan<Committed>, Result<Completion<T>, Error>) {
        let mut objects = Vec::with_capacity(plan.dependencies.len());
        for dep in &plan.dependencies {
            let (version, value) = self.store().read(dep.input.object);
            if version != dep.input.version {
                let missing = Error::MissingInput(dep.input);
                return (plan.next(), Err(missing));
            }
            objects.push((dep.output, value));
        }
        let (output, writes) = task.execute(&TaskView(&objects));
        let deps = &plan.dependencies;
        let slot = |object| deps.iter().position(|dep| dep.input.object == object);
        if let Some(&(object, _)) = writes.iter().find(|(object, _)| slot(*object).is_none()) {
            // Commit the inputs unchanged, so that successors find their versions.
            self.store().commit(&objects);
            return (plan.next(), Err(Error::UndeclaredAccess(object)));
        }
        for (object, value) in writes {
            objects[slot(object).unwrap()].1 = Some(value);
        }
        self.store().commit(&objects);
        let completion = Completion {
            plan: plan.0.clone(),
            output,
            new_state: objects,
        };
        (plan.next(), Ok(completion))
    }

    /// Step 5. Signal every output version. No store access follows the first signal: a
    /// consumer or a transfer can take over at once.
    fn signal(&self, plan: TaskExecutionPlan<Committed>) {
        for dep in &plan.dependencies {
            self.vdp().signal(dep.output);
        }
    }

    /// Steps 3 to 5 in order. A task that fails in `run` still signals.
    fn run_task(
        &self,
        plan: TaskExecutionPlan<Sent>,
        task: T,
    ) -> impl Future<Output = Result<Completion<T>, Error>> {
        async move {
            let plan = self.await_deps(plan).await;
            let (plan, completion) = self.run(plan, &task);
            self.signal(plan);
            completion
        }
    }
}

/// The worker of both backends: one address space with a store and a VDP.
pub struct Node<S, D> {
    pub(crate) store: Arc<S>,
    pub(crate) vdp: D,
}

impl<S: CommitStore<Value = T::Value>, D: VersionedDependencyPassing, T: DeterTask> Worker<T>
    for Node<S, D>
{
    type Store = S;
    type Vdp = D;
    fn store(&self) -> &S {
        &self.store
    }
    fn vdp(&self) -> &D {
        &self.vdp
    }
}
