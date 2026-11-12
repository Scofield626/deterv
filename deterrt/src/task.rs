//! A task from dispatch to completion: its body, its plan, and the values that pass through
//! `dispatch` and `join`.
use crate::{Error, ObjId, ObjectVersion, WorkerId};
use std::marker::PhantomData;
use std::ops::Deref;
use std::sync::Arc;
use tokio::sync::oneshot;

/// A deterministic body with a complete declared read/write footprint.
/// Bodies use only the supplied view, return writes, and perform no out-of-band store effects.
pub trait DeterTask: Send + 'static {
    type Value: Clone + Send + 'static;
    type Output: Send + 'static;
    fn accesses(&self) -> &[ObjId];
    fn execute(
        &self,
        view: &TaskView<'_, Self::Value>,
    ) -> (Self::Output, Vec<(ObjId, Self::Value)>);
}

/// One declared object: the version the task waits for and the version it signals.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Dependency {
    pub input: ObjectVersion,
    pub output: ObjectVersion,
    /// The worker that produces `input`, if not the task's own. Every worker holds the
    /// initial version.
    pub source: Option<WorkerId>,
}

/// What the planner fixes for one task: its position, its worker, and its dependencies.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TaskPlan {
    /// The task's position in the log.
    pub invocation: u64,
    pub worker: WorkerId,
    pub dependencies: Vec<Dependency>,
}

/// A task's plan at one stage of its life. Each step takes the plan at one stage and returns
/// it at the next, and a plan cannot be copied, so the steps of one task cannot run out of
/// order or twice. A step that takes the wrong stage does not compile:
///
/// ```compile_fail
/// use deterrt::{DeterTask, TaskExecutionPlan, Sent, Worker};
/// fn run_before_await<T: DeterTask>(worker: &impl Worker<T>, task: &T) {
///     let plan: TaskExecutionPlan<Sent> = todo!();
///     worker.run(plan, task);
/// }
/// ```
#[must_use = "a plan that is dropped leaves the task's successors waiting"]
pub struct TaskExecutionPlan<Stage>(pub(crate) Arc<TaskPlan>, PhantomData<Stage>);

/// `assign_versions` returned the plan; `send` takes it.
pub enum Assigned {}
/// `send` passed the plan to its worker; `await_deps` takes it.
pub enum Sent {}
/// `await_deps` returned the plan; `run` takes it.
pub enum Ready {}
/// `run` returned the plan; `signal` takes it.
pub enum Committed {}

impl TaskExecutionPlan<Assigned> {
    pub(crate) fn new(plan: TaskPlan) -> Self {
        Self(Arc::new(plan), PhantomData)
    }
}

impl<Stage> TaskExecutionPlan<Stage> {
    pub(crate) fn next<Next>(self) -> TaskExecutionPlan<Next> {
        TaskExecutionPlan(self.0, PhantomData)
    }
}

impl<Stage> Deref for TaskExecutionPlan<Stage> {
    type Target = TaskPlan;
    fn deref(&self) -> &TaskPlan {
        &self.0
    }
}

/// A declared object's value, `None` if absent, at a version.
pub(crate) type Object<V> = (ObjectVersion, Option<V>);

/// The declared objects as the worker read them before the body runs.
pub struct TaskView<'a, V>(pub(crate) &'a [Object<V>]);

impl<V: Clone> TaskView<'_, V> {
    pub fn get(&self, object: ObjId) -> Option<V> {
        let read = self.0.iter().find(|read| read.0.object == object);
        read.unwrap_or_else(|| panic!("read outside the declared footprint: {object}"))
            .1
            .clone()
    }
}

/// `dispatch` returns it: the receiving end of the task's completion. Dropping it detaches
/// execution.
pub struct TaskHandle<T: DeterTask>(pub(crate) oneshot::Receiver<Result<Completion<T>, Error>>);

/// `join` returns it.
pub struct Completion<T: DeterTask> {
    pub plan: Arc<TaskPlan>,
    pub output: T::Output,
    /// Every declared object as the task left it, at its output version.
    pub new_state: Vec<Object<T::Value>>,
}
