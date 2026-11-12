//! A task from dispatch to completion: its body, its plan, and the values that pass through
//! `dispatch` and `join`.
use crate::{Error, ObjId, ObjectVersion, WorkerId};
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

/// A task's position in the log.
pub type InvocationId = u64;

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
    pub invocation: InvocationId,
    pub worker: WorkerId,
    pub dependencies: Vec<Dependency>,
}

/// A declared object's value, `None` if absent, at a version.
pub type Object<V> = (ObjectVersion, Option<V>);

/// The declared objects as the worker read them before the body runs.
pub struct TaskView<'a, V>(pub(crate) &'a [Object<V>]);

impl<V: Clone> TaskView<'_, V> {
    pub fn get(&self, object: ObjId) -> Option<V> {
        let read = self.0.iter().find(|read| read.0.object == object);
        read.unwrap_or_else(|| panic!("read outside the registered footprint: {object}"))
            .1
            .clone()
    }
}

/// A task with its plan, between the planner and its worker.
pub(crate) struct AssignedTask<T: DeterTask> {
    pub(crate) plan: Arc<TaskPlan>,
    pub(crate) task: T,
}

/// `dispatch` returns it: the receiving end of the task's completion. Dropping it detaches
/// execution.
pub struct TaskHandle<T: DeterTask>(pub(crate) oneshot::Receiver<Result<Completion<T>, Error>>);

impl<T: DeterTask> TaskHandle<T> {
    pub async fn join(self) -> Result<Completion<T>, Error> {
        self.0.await.map_err(|e| Error::TaskFailed(e.to_string()))?
    }
}

/// `join` returns it.
pub struct Completion<T: DeterTask> {
    pub(crate) plan: Arc<TaskPlan>,
    pub output: T::Output,
    /// Every declared object as the task left it, at its output version.
    pub new_state: Vec<Object<T::Value>>,
}

impl<T: DeterTask> Completion<T> {
    pub fn plan(&self) -> &TaskPlan {
        &self.plan
    }
}
