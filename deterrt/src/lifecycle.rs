use crate::task::{AssignedTask, Completion, DeterTask, TaskPlan, TaskView};
use crate::vdp::VersionedDependencyPassing;
use crate::{CommitStore, Error};
use futures_util::future::join_all;
use std::sync::Arc;
use tokio::sync::oneshot;

/// One address space: a store and the VDP instance that says when its objects are ready.
/// It multiplexes task executions over executor threads.
pub(crate) struct Worker<S: CommitStore, D: VersionedDependencyPassing> {
    pub(crate) store: Arc<S>,
    pub(crate) vdp: D,
}

impl<S: CommitStore, D: VersionedDependencyPassing> Worker<S, D> {
    /// Run the task on this worker's executor threads and send its completion to `done`.
    pub(crate) fn spawn<T: DeterTask<Value = S::Value>>(
        self: Arc<Self>,
        job: AssignedTask<T>,
        done: oneshot::Sender<Result<Completion<T::Output>, Error>>,
    ) {
        tokio::spawn(async move {
            let _ = done.send(self.run_task(job).await);
        });
    }

    /// The worker path of every backend: wait for the inputs, run and commit the body, then
    /// signal the successors. A rejected body still signals, so its successors proceed.
    async fn run_task<T: DeterTask<Value = S::Value>>(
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
        join_all(plan.dependencies.iter().map(|dep| self.vdp.wait(dep.input))).await;
    }

    /// Execute the body and apply its writes. A write outside the declared footprint rejects
    /// the body: none of its writes are applied.
    fn run<T: DeterTask<Value = S::Value>>(
        &self,
        plan: &TaskPlan,
        task: &T,
    ) -> Result<T::Output, Error> {
        let store = &*self.store;
        let (output, writes) = task.execute(&TaskView { store, plan });
        if let Some(write) = writes.iter().find(|write| !plan.declares(write.0)) {
            return Err(Error::UndeclaredAccess(write.0));
        }
        store.apply(plan.invocation, &writes);
        Ok(output)
    }

    /// No store access after the first signal: a consumer or transfer can take over at once.
    fn signal(&self, plan: &TaskPlan) {
        for dep in &plan.dependencies {
            self.vdp.signal(dep.output);
        }
    }
}
