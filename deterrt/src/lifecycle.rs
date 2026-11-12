use crate::store::ResidentStore;
use crate::vdp::VersionedDependencyPassing;
use crate::{CommitStore, DeterRt, Error, ObjId, TaskPlan, WorkerId};
use std::marker::PhantomData;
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
            self.plan
                .dependencies
                .iter()
                .any(|d| d.input.object == object),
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

#[must_use = "A ready task owns dependencies until execution, commit, and publication"]
pub struct ReadyTask<S: CommitStore<Value = T::Value>, T: DeterTask> {
    plan: Arc<TaskPlan>,
    task: T,
    resident: Arc<ResidentStore<S>>,
}

impl<S: CommitStore<Value = T::Value>, T: DeterTask> ReadyTask<S, T> {
    pub fn plan(&self) -> &TaskPlan {
        &self.plan
    }

    /// This shared step runs the registered body; it is not a backend-specific operation.
    pub fn execute(self) -> Result<ExecutedTask<S, T>, Error> {
        let view = TaskView {
            store: &self.resident.store,
            plan: &self.plan,
        };
        let (output, writes) = self.task.execute(&view);
        for (object, _) in &writes {
            if !self
                .plan
                .dependencies
                .iter()
                .any(|d| d.input.object == *object)
            {
                return Err(Error::UndeclaredAccess(*object));
            }
        }
        Ok(ExecutedTask {
            plan: self.plan,
            resident: self.resident,
            output,
            writes,
            task: PhantomData,
        })
    }
}

#[must_use]
pub struct ExecutedTask<S: CommitStore<Value = T::Value>, T: DeterTask> {
    plan: Arc<TaskPlan>,
    resident: Arc<ResidentStore<S>>,
    output: T::Output,
    writes: Vec<(ObjId, T::Value)>,
    task: PhantomData<T>,
}

impl<S: CommitStore<Value = T::Value>, T: DeterTask> ExecutedTask<S, T> {
    pub fn plan(&self) -> &TaskPlan {
        &self.plan
    }
}

#[must_use = "Committed successors must be published"]
pub struct CommittedTask<S: CommitStore<Value = T::Value>, T: DeterTask> {
    plan: Arc<TaskPlan>,
    resident: Arc<ResidentStore<S>>,
    output: T::Output,
    task: PhantomData<T>,
}

impl<S: CommitStore<Value = T::Value>, T: DeterTask> CommittedTask<S, T> {
    pub fn plan(&self) -> &TaskPlan {
        &self.plan
    }
}

pub struct Completion<O> {
    plan: Arc<TaskPlan>,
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
    task: JoinHandle<Result<Completion<T::Output>, Error>>,
    invocation: PhantomData<T>,
}

impl<T: DeterTask> TaskHandle<T> {
    pub fn plan(&self) -> &TaskPlan {
        &self.plan
    }
    pub(crate) async fn join(self, run: u64) -> Result<Completion<T::Output>, Error> {
        if self.plan.invocation.run != run {
            return Err(Error::WrongRuntime);
        }
        let completion = self
            .task
            .await
            .map_err(|e| Error::TaskFailed(e.to_string()))??;
        assert_eq!(*completion.plan, *self.plan);
        Ok(completion)
    }
}

/// One address space and store, multiplexing task executions over executor threads.
pub struct Worker<S: CommitStore, D: VersionedDependencyPassing> {
    pub(crate) id: WorkerId,
    pub(crate) run: u64,
    pub(crate) resident: Arc<ResidentStore<S>>,
    pub(crate) dependencies: D,
}

impl<S: CommitStore, D: VersionedDependencyPassing> Worker<S, D> {
    pub fn id(&self) -> WorkerId {
        self.id
    }

    pub(crate) fn check_plan(&self, plan: &TaskPlan) -> Result<(), Error> {
        if plan.invocation.run != self.run {
            return Err(Error::WrongRuntime);
        }
        if plan.worker != self.id {
            return Err(Error::WrongWorker);
        }
        Ok(())
    }

    pub(crate) async fn acquire<T: DeterTask<Value = S::Value>>(
        &self,
        job: AssignedTask<T>,
    ) -> Result<ReadyTask<S, T>, Error> {
        self.check_plan(&job.plan)?;
        for dep in &job.plan.dependencies {
            self.dependencies.wait(dep.input).await;
            self.resident.check(dep.input);
        }
        Ok(ReadyTask {
            plan: job.plan,
            task: job.task,
            resident: self.resident.clone(),
        })
    }

    pub(crate) fn commit<T: DeterTask<Value = S::Value>>(
        &self,
        executed: ExecutedTask<S, T>,
    ) -> Result<CommittedTask<S, T>, Error> {
        self.check_plan(&executed.plan)?;
        if !Arc::ptr_eq(&self.resident, &executed.resident) {
            return Err(Error::WrongWorker);
        }
        self.resident.commit(&executed.plan, &executed.writes);
        Ok(CommittedTask {
            plan: executed.plan,
            resident: executed.resident,
            output: executed.output,
            task: PhantomData,
        })
    }

    pub(crate) fn publish<T: DeterTask<Value = S::Value>>(
        &self,
        committed: CommittedTask<S, T>,
    ) -> Result<Completion<T::Output>, Error> {
        self.check_plan(&committed.plan)?;
        if !Arc::ptr_eq(&self.resident, &committed.resident) {
            return Err(Error::WrongWorker);
        }
        // No store access after the first signal: a consumer or transfer can take over at once.
        for dep in &committed.plan.dependencies {
            self.dependencies.signal(dep.output);
        }
        Ok(Completion {
            plan: committed.plan,
            output: committed.output,
        })
    }
}

/// Both dispatch implementations move the assigned task into this same worker lifecycle.
pub(crate) fn dispatch<R: DeterRt<T>, T: DeterTask>(
    worker: Arc<R::Worker>,
    job: AssignedTask<T>,
) -> TaskHandle<T> {
    let plan = job.plan.clone();
    let task = tokio::spawn(async move {
        let ready = R::acquire(&worker, job).await?;
        let executed = ready.execute()?;
        let committed = R::commit(&worker, executed)?;
        R::publish(&worker, committed)
    });
    TaskHandle {
        plan,
        task,
        invocation: PhantomData,
    }
}
