use crate::store::ResidentStore;
use crate::vdp::VersionedDependencyPassing;
use crate::{CommitStore, Error, ObjId, TaskPlan, WorkerId};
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
pub struct TaskHandle<T: DeterTask> {
    pub(crate) plan: Arc<TaskPlan>,
    pub(crate) task: JoinHandle<Result<Completion<T::Output>, Error>>,
}

/// One address space and store, multiplexing task executions over executor threads.
pub struct Worker<S: CommitStore, D: VersionedDependencyPassing> {
    pub(crate) id: WorkerId,
    pub(crate) run: u64,
    pub(crate) resident: Arc<ResidentStore<S>>,
    pub(crate) dependencies: D,
}

impl<S: CommitStore, D: VersionedDependencyPassing> Worker<S, D> {
    pub(crate) fn check_plan(&self, plan: &TaskPlan) -> Result<(), Error> {
        if plan.invocation.run != self.run {
            return Err(Error::WrongRuntime);
        }
        if plan.worker != self.id {
            return Err(Error::WrongWorker);
        }
        Ok(())
    }

    /// Wait until every input is installed and exclusively usable here.
    pub(crate) async fn await_deps(&self, plan: &TaskPlan) {
        for dep in &plan.dependencies {
            self.dependencies.wait(dep.input, dep.source).await;
            self.resident.check(dep.input);
        }
    }

    /// Execute the body, apply its writes, and advance every declared version, readers included.
    pub(crate) fn run<T: DeterTask<Value = S::Value>>(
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
    pub(crate) fn signal(&self, plan: &TaskPlan) {
        for dep in &plan.dependencies {
            self.dependencies.signal(dep.output);
        }
    }
}
