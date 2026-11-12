use crate::task::{Completion, DeterTask, TaskPlan, TaskView};
use crate::vdp::VersionedDependencyPassing;
use crate::{CommitStore, Error};
use futures_util::future::join_all;
use std::sync::Arc;
use tokio::sync::oneshot;

/// A store and the VDP that says when its objects are ready there.
pub(crate) struct Worker<S, D> {
    pub(crate) store: Arc<S>,
    pub(crate) vdp: D,
}

impl<S: CommitStore, D: VersionedDependencyPassing> Worker<S, D> {
    /// Spawn the task and send its completion to `done`.
    pub(crate) fn spawn<T: DeterTask<Value = S::Value>>(
        self: Arc<Self>,
        plan: Arc<TaskPlan>,
        task: T,
        done: oneshot::Sender<Result<Completion<T>, Error>>,
    ) {
        tokio::spawn(async move {
            let _ = done.send(self.run_task(plan, task).await);
        });
    }

    /// The worker path of every backend: wait for the inputs, run and commit the body, then
    /// signal the successors. A task that fails still signals them.
    async fn run_task<T: DeterTask<Value = S::Value>>(
        &self,
        plan: Arc<TaskPlan>,
        task: T,
    ) -> Result<Completion<T>, Error> {
        self.await_deps(&plan).await;
        let completion = self.run(&plan, &task);
        self.signal(&plan);
        completion
    }

    /// Wait until every input is stored here. Every wait starts
    /// before any is awaited, so remote inputs are requested together.
    async fn await_deps(&self, plan: &TaskPlan) {
        join_all(plan.dependencies.iter().map(|dep| self.vdp.wait(dep.input))).await;
    }

    /// Read every input, run the body on them, and commit every declared object at its output
    /// version. An object the body does not write keeps its value.
    fn run<T: DeterTask<Value = S::Value>>(
        &self,
        plan: &Arc<TaskPlan>,
        task: &T,
    ) -> Result<Completion<T>, Error> {
        let mut objects = Vec::with_capacity(plan.dependencies.len());
        for dep in &plan.dependencies {
            let (version, value) = self.store.read(dep.input.object);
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
            self.store.commit(&objects);
            return Err(Error::UndeclaredAccess(object));
        }
        for (object, value) in writes {
            objects[slot(object).unwrap()].1 = Some(value);
        }
        self.store.commit(&objects);
        Ok(Completion {
            plan: plan.clone(),
            output,
            new_state: objects,
        })
    }

    /// No store access after the first signal: a consumer or transfer can take over at once.
    fn signal(&self, plan: &TaskPlan) {
        for dep in &plan.dependencies {
            self.vdp.signal(dep.output);
        }
    }
}
