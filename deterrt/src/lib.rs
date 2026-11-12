//! Deterministic runtime lifecycle. No Verus; `Remote` uses Remora's ported networking from deterv.
//!
//! `DeterRt` and `Worker` list the steps of one task, in order. `Local` and `Remote` differ
//! in `DeterRt::send` (how a task reaches its worker) and in `Worker::Vdp` (how an input
//! becomes ready there).
#![forbid(unsafe_code)]

mod local;
mod placement;
mod planner;
mod remote;
mod store;
mod task;
pub mod vdp;

pub use deterv::distributed::unverified::ProxyInfo;
use futures_util::future::join_all;
pub use local::Local;
pub use placement::Placement;
pub use remote::{Remote, Wire};
use serde::{Deserialize, Serialize};
use std::future::Future;
use std::sync::Arc;
pub use store::{CommitStore, MemoryStore};
use task::Object;
pub use task::{Completion, Dependency, DeterTask, TaskHandle, TaskPlan, TaskView};
use vdp::VersionedDependencyPassing;

pub type ObjId = u64;
pub type WorkerId = usize;
/// How many times an object has been accessed, counted from `INITIAL_VERSION`.
pub type Version = u64;
/// Every object's version before its first access; never waited for.
pub const INITIAL_VERSION: Version = 2;

/// Global dependency name; readiness for this name is local to a worker.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub struct ObjectVersion {
    pub object: ObjId,
    pub version: Version,
}

#[derive(Debug, PartialEq, Eq, Serialize, Deserialize)]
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
    fn assign_versions(&mut self, task: &T) -> Result<Arc<TaskPlan>, Error>;

    /// Step 2. Send the task to the plan's worker, which runs `Worker::run_task`. Panics
    /// unless `plan` is the earliest plan not sent yet.
    fn send(&mut self, plan: Arc<TaskPlan>, task: T) -> TaskHandle<T>;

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
    fn await_deps(&self, plan: &TaskPlan) -> impl Future<Output = ()> {
        async move {
            let deps = plan.dependencies.iter();
            join_all(deps.map(|dep| self.vdp().wait(dep.input, dep.source))).await;
        }
    }

    /// Step 4. Read every input, run the body on them, and commit every declared object at its
    /// output version. An object the body does not write keeps its value.
    fn run(&self, plan: &Arc<TaskPlan>, task: &T) -> Result<Completion<T>, Error> {
        let mut objects = read_inputs(self.store(), plan)?;
        let (output, writes) = task.execute(&TaskView(&objects));
        if let Err(rejected) = apply_writes(plan, &mut objects, writes) {
            // Commit the inputs unchanged, so that successors find their versions.
            self.store().commit(&objects);
            return Err(rejected);
        }
        self.store().commit(&objects);
        Ok(Completion {
            plan: plan.clone(),
            output,
            new_state: objects,
        })
    }

    /// Step 5. Signal every output version. No store access follows the first signal: a
    /// consumer or a transfer can take over at once.
    fn signal(&self, plan: &TaskPlan) {
        for dep in &plan.dependencies {
            self.vdp().signal(dep.output);
        }
    }

    /// Steps 3 to 5 in order. A task that fails in `run` still signals.
    fn run_task(
        &self,
        plan: Arc<TaskPlan>,
        task: T,
    ) -> impl Future<Output = Result<Completion<T>, Error>> {
        async move {
            self.await_deps(&plan).await;
            let completion = self.run(&plan, &task);
            self.signal(&plan);
            completion
        }
    }
}

/// Each declared object as the store holds it, under its output version. Fails if the store
/// holds an input at another version than the plan assigns.
fn read_inputs<S: CommitStore>(store: &S, plan: &TaskPlan) -> Result<Vec<Object<S::Value>>, Error> {
    let mut objects = Vec::with_capacity(plan.dependencies.len());
    for dep in &plan.dependencies {
        let (version, value) = store.read(dep.input.object);
        if version != dep.input.version {
            return Err(Error::MissingInput(dep.input));
        }
        objects.push((dep.output, value));
    }
    Ok(objects)
}

/// Give each written object its new value. A write to an undeclared object rejects them all.
fn apply_writes<V>(
    plan: &TaskPlan,
    objects: &mut [Object<V>],
    writes: Vec<(ObjId, V)>,
) -> Result<(), Error> {
    let deps = &plan.dependencies;
    let slot = |object| deps.iter().position(|dep| dep.input.object == object);
    if let Some(&(object, _)) = writes.iter().find(|(object, _)| slot(*object).is_none()) {
        return Err(Error::UndeclaredAccess(object));
    }
    for (object, value) in writes {
        objects[slot(object).unwrap()].1 = Some(value);
    }
    Ok(())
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
