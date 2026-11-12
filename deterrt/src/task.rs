//! A task from registration to completion: its body, its plan, and the values that pass
//! through `register`, `dispatch`, and `join`.
use crate::{CommitStore, Error, ObjId, ObjectVersion, WorkerId};
use std::sync::Arc;
use tokio::sync::oneshot;

/// A deterministic body with a complete declared read/write footprint.
/// Bodies use only the supplied view, return writes, and perform no out-of-band store effects.
pub trait DeterTask: Send + 'static {
    type Value: Send + 'static;
    type Output: Send + 'static;
    fn accesses(&self) -> &[ObjId];
    fn execute(
        &self,
        view: &TaskView<'_, Self::Value>,
    ) -> (Self::Output, Vec<(ObjId, Self::Value)>);
}

/// A task's position in the planner's order.
pub type InvocationId = u64;

/// One declared object: the version the task waits for and the version it signals.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Dependency {
    pub input: ObjectVersion,
    pub output: ObjectVersion,
    /// The worker that produces `input` or holds its initial version, if not the task's own.
    pub source: Option<WorkerId>,
}

/// What the planner fixes for one task: its position, its worker, and its dependencies.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TaskPlan {
    pub invocation: InvocationId,
    pub worker: WorkerId,
    pub dependencies: Vec<Dependency>,
}

impl TaskPlan {
    pub(crate) fn declares(&self, object: ObjId) -> bool {
        self.dependencies.iter().any(|d| d.input.object == object)
    }
}

/// Read access exists only while a ready invocation owns its dependencies.
pub struct TaskView<'a, V> {
    pub(crate) store: &'a dyn CommitStore<Value = V>,
    pub(crate) plan: &'a TaskPlan,
}

impl<V: Send + 'static> TaskView<'_, V> {
    pub fn get(&self, object: ObjId) -> Option<V> {
        assert!(
            self.plan.declares(object),
            "read outside the registered footprint: {object}"
        );
        self.store.read(object)
    }
}

/// `register` returns it; `dispatch` consumes it.
#[must_use = "Dropping an assigned task leaves its successors waiting"]
pub struct AssignedTask<T: DeterTask> {
    pub(crate) plan: Arc<TaskPlan>,
    pub(crate) task: T,
}

impl<T: DeterTask> AssignedTask<T> {
    pub fn plan(&self) -> &TaskPlan {
        &self.plan
    }
}

/// `dispatch` returns it: the receiving end of the task's completion. Dropping it detaches
/// execution.
pub struct TaskHandle<T: DeterTask>(
    pub(crate) oneshot::Receiver<Result<Completion<T::Output>, Error>>,
);

impl<T: DeterTask> TaskHandle<T> {
    pub async fn join(self) -> Result<Completion<T::Output>, Error> {
        self.0.await.map_err(|e| Error::TaskFailed(e.to_string()))?
    }
}

/// `join` returns it.
pub struct Completion<O> {
    pub(crate) plan: Arc<TaskPlan>,
    pub output: O,
}

impl<O> Completion<O> {
    pub fn plan(&self) -> &TaskPlan {
        &self.plan
    }
}
