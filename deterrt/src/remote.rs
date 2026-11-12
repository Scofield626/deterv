//! Remote execution over independent stores and queued Fetch/Deliver messages. The transport in
//! this standalone prototype is in-process; no existing Remora networking is wired here.
use crate::lifecycle::dispatch;
use crate::store::ResidentStore;
use crate::vdp::{LocalVdp, VersionedDependencyPassing};
use crate::{
    AssignedTask, CommittedTask, Completion, DeterRt, DeterTask, Error, ExecutedTask, ObjId,
    ObjectVersion, Planner, ReadyTask, TaskHandle, TaskPlan, TransferStore, Worker, WorkerId,
    INITIAL_VERSION,
};
use std::collections::HashMap;
use std::sync::{Arc, Mutex};
use tokio::sync::mpsc::{self, UnboundedSender};
use tokio::task::{JoinHandle, JoinSet};

enum Message<V> {
    Fetch {
        dependency: ObjectVersion,
        destination: WorkerId,
    },
    Deliver {
        dependency: ObjectVersion,
        value: Option<V>,
    },
}

/// Requests remote inputs, then waits locally. Object data never goes through wait/signal.
pub struct RemoteVdp<S: TransferStore> {
    id: WorkerId,
    local: LocalVdp,
    resident: Arc<ResidentStore<S>>,
    sources: Mutex<HashMap<ObjectVersion, WorkerId>>,
    network: Arc<Vec<UnboundedSender<Message<S::Value>>>>,
}

impl<S: TransferStore> RemoteVdp<S> {
    fn route(&self, plan: &TaskPlan) {
        let mut sources = self.sources.lock().unwrap();
        for dep in &plan.dependencies {
            if dep.source != self.id {
                assert!(
                    sources.insert(dep.input, dep.source).is_none(),
                    "input already assigned"
                );
            }
        }
    }

    async fn fetch(&self, dependency: ObjectVersion, destination: WorkerId) {
        // A request can precede its producer. This wait consumes source-side readiness.
        self.local.wait(dependency).await;
        let value = self.resident.take(dependency);
        self.network[destination]
            .send(Message::Deliver { dependency, value })
            .unwrap_or_else(|_| panic!("destination worker stopped"));
    }

    fn deliver(&self, dependency: ObjectVersion, value: Option<S::Value>) {
        self.resident.install(dependency, value);
        self.local.signal(dependency);
    }
}

impl<S: TransferStore> VersionedDependencyPassing for RemoteVdp<S> {
    async fn wait(&self, dependency: ObjectVersion) {
        let source = self.sources.lock().unwrap().remove(&dependency);
        if let Some(source) = source {
            self.network[source]
                .send(Message::Fetch {
                    dependency,
                    destination: self.id,
                })
                .unwrap_or_else(|_| panic!("source worker stopped"));
        }
        self.local.wait(dependency).await;
    }
    fn signal(&self, dependency: ObjectVersion) {
        self.local.signal(dependency);
    }
}

pub struct Remote<S: TransferStore> {
    run: u64,
    workers: Vec<Arc<Worker<S, RemoteVdp<S>>>>,
    handlers: Vec<JoinHandle<()>>,
}

impl<S: TransferStore> Remote<S> {
    /// Worker IDs are store indices. `owners` includes every declared object, including absent
    /// ones. Each object's initial value must reside at its owner, with no out-of-band writes.
    /// Call inside a Tokio runtime; this starts the workers' message handlers.
    pub fn new(stores: Vec<S>, owners: &[(ObjId, WorkerId)]) -> Result<(Self, Planner), Error> {
        let planner = Planner::new(stores.len(), owners)?;
        let (senders, receivers): (Vec<_>, Vec<_>) =
            (0..stores.len()).map(|_| mpsc::unbounded_channel()).unzip();
        let network = Arc::new(senders);
        let mut workers = Vec::new();
        for (id, store) in stores.into_iter().enumerate() {
            let initial: Vec<_> = owners
                .iter()
                .filter(|(_, owner)| *owner == id)
                .map(|&(object, _)| ObjectVersion {
                    object,
                    version: INITIAL_VERSION,
                })
                .collect();
            let resident = Arc::new(ResidentStore::new(store, initial.iter().copied()));
            let local = LocalVdp::default();
            for d in initial {
                local.signal(d);
            }
            let dependencies = RemoteVdp {
                id,
                local,
                resident: resident.clone(),
                sources: Mutex::new(HashMap::new()),
                network: network.clone(),
            };
            workers.push(Arc::new(Worker {
                id,
                run: planner.run,
                resident,
                dependencies,
            }));
        }
        let mut handlers = Vec::new();
        for (worker, mut inbox) in workers.iter().cloned().zip(receivers) {
            handlers.push(tokio::spawn(async move {
                let mut transfers = JoinSet::new();
                loop {
                    tokio::select! {
                        message = inbox.recv() => match message {
                            Some(Message::Fetch { dependency, destination }) => {
                                let worker = worker.clone();
                                transfers.spawn(async move { worker.dependencies.fetch(dependency, destination).await; });
                            }
                            Some(Message::Deliver { dependency, value }) => worker.dependencies.deliver(dependency, value),
                            None => break,
                        },
                        result = transfers.join_next(), if !transfers.is_empty() => {
                            result.unwrap().expect("dependency transfer failed");
                        }
                    }
                }
            }));
        }
        Ok((
            Self {
                run: planner.run,
                workers,
                handlers,
            },
            planner,
        ))
    }

    pub fn worker(&self, id: WorkerId) -> Option<&Worker<S, RemoteVdp<S>>> {
        self.workers.get(id).map(AsRef::as_ref)
    }
}

impl<S: TransferStore> Drop for Remote<S> {
    fn drop(&mut self) {
        // Drop only after joining dispatched work. Aborting a receiver also drops its JoinSet.
        for handler in &self.handlers {
            handler.abort();
        }
    }
}

impl<S, T> DeterRt<T> for Remote<S>
where
    S: TransferStore<Value = T::Value>,
    T: DeterTask,
{
    type Planner = Planner;
    type Worker = Worker<S, RemoteVdp<S>>;
    type Store = S;
    type Handle = TaskHandle<T>;

    fn worker_id(worker: &Self::Worker) -> WorkerId {
        worker.id
    }
    fn handle_plan(handle: &Self::Handle) -> &TaskPlan {
        handle.plan()
    }
    fn register(
        planner: &mut Planner,
        task: T,
        worker: WorkerId,
    ) -> Result<AssignedTask<T>, Error> {
        planner.register(task, worker)
    }
    fn dispatch(&self, job: AssignedTask<T>) -> Result<Self::Handle, Error> {
        if job.plan().invocation.run != self.run {
            return Err(Error::WrongRuntime);
        }
        let worker = self
            .workers
            .get(job.plan().worker)
            .ok_or(Error::UnknownWorker(job.plan().worker))?;
        Ok(dispatch::<Self, T>(worker.clone(), job))
    }
    async fn acquire(
        worker: &Self::Worker,
        job: AssignedTask<T>,
    ) -> Result<ReadyTask<S, T>, Error> {
        worker.check_plan(job.plan())?;
        worker.dependencies.route(job.plan());
        worker.acquire(job).await
    }
    fn commit(
        worker: &Self::Worker,
        executed: ExecutedTask<S, T>,
    ) -> Result<CommittedTask<S, T>, Error> {
        worker.commit(executed)
    }
    fn publish(
        worker: &Self::Worker,
        committed: CommittedTask<S, T>,
    ) -> Result<Completion<T::Output>, Error> {
        worker.publish(committed)
    }
    async fn join(&self, handle: Self::Handle) -> Result<Completion<T::Output>, Error> {
        handle.join(self.run).await
    }
}
