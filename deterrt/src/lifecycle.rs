use crate::store::ResidentStore;
use crate::vdp::VersionedDependencyPassing;
use crate::{CommitStore, Error, ObjId, TaskPlan};
use futures_util::future::join_all;
use std::sync::Arc;
use tokio::task::JoinHandle;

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

/// Read access exists only while a ready invocation owns its dependencies.
pub struct TaskView<'a, V> {
    store: &'a dyn CommitStore<Value = V>,
    plan: &'a TaskPlan,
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

pub struct Completion<O> {
    pub(crate) plan: Arc<TaskPlan>,
    pub output: O,
}

impl<O> Completion<O> {
    pub fn plan(&self) -> &TaskPlan {
        &self.plan
    }
}

/// Dropping the handle detaches execution, as with Tokio's JoinHandle.
pub struct TaskHandle<T: DeterTask>(pub(crate) JoinHandle<Result<Completion<T::Output>, Error>>);

impl<T: DeterTask> TaskHandle<T> {
    pub async fn join(self) -> Result<Completion<T::Output>, Error> {
        self.0.await.map_err(|e| Error::TaskFailed(e.to_string()))?
    }
}

/// One address space and store, multiplexing task executions over executor threads.
pub(crate) struct Worker<S: CommitStore, D: VersionedDependencyPassing> {
    pub(crate) resident: Arc<ResidentStore<S>>,
    pub(crate) dependencies: D,
}

impl<S: CommitStore, D: VersionedDependencyPassing> Worker<S, D> {
    /// The worker path of every backend: wait for the inputs, run and commit the body, then
    /// signal the successors. A rejected body commits no writes; its successors proceed.
    pub(crate) async fn run_task<T: DeterTask<Value = S::Value>>(
        &self,
        job: AssignedTask<T>,
    ) -> Result<Completion<T::Output>, Error> {
        self.await_deps(&job.plan).await;
        let output = self.run(&job.plan, &job.task);
        self.signal(&job.plan);
        Ok(Completion {
            plan: job.plan,
            output: output?,
        })
    }

    /// Wait until every input is installed and exclusively usable here. Every wait starts
    /// before any is awaited, so remote inputs are requested together.
    async fn await_deps(&self, plan: &TaskPlan) {
        let inputs = plan.dependencies.iter().map(|dep| dep.input);
        join_all(inputs.clone().map(|input| self.dependencies.wait(input))).await;
        inputs.for_each(|input| self.resident.check(input));
    }

    /// Execute the body, apply its writes, and advance every declared version, readers included.
    fn run<T: DeterTask<Value = S::Value>>(
        &self,
        plan: &TaskPlan,
        task: &T,
    ) -> Result<T::Output, Error> {
        let view = TaskView {
            store: &self.resident.store,
            plan,
        };
        let (output, mut writes) = task.execute(&view);
        let undeclared = writes.iter().map(|w| w.0).find(|&o| !plan.declares(o));
        if undeclared.is_some() {
            writes.clear();
        }
        self.resident.commit(plan, &writes);
        undeclared.map_or(Ok(output), |o| Err(Error::UndeclaredAccess(o)))
    }

    /// No store access after the first signal: a consumer or transfer can take over at once.
    fn signal(&self, plan: &TaskPlan) {
        for dep in &plan.dependencies {
            self.dependencies.signal(dep.output);
        }
    }
}
