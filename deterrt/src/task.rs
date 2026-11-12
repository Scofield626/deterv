//! A task from dispatch to completion: its body, its plan, and the values that pass through
//! `dispatch` and `join`.
use crate::{Error, ObjId, ObjectVersion, Wire, WorkerId};
use serde::{Deserialize, Serialize};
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
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct Dependency {
    pub input: ObjectVersion,
    pub output: ObjectVersion,
    /// The worker that produces `input`, if not the task's own. Every worker holds the
    /// initial version.
    pub source: Option<WorkerId>,
}

/// What the planner fixes for one task: its position, its worker, and its dependencies.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct TaskPlan {
    /// The task's position in the log.
    pub invocation: u64,
    pub worker: WorkerId,
    pub dependencies: Vec<Dependency>,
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
#[derive(Serialize, Deserialize)]
#[serde(bound = "T::Value: Wire, T::Output: Wire")]
pub struct Completion<T: DeterTask> {
    pub plan: Arc<TaskPlan>,
    pub output: T::Output,
    /// Every declared object as the task left it, at its output version.
    pub new_state: Vec<Object<T::Value>>,
}
