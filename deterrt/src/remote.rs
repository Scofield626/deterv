//! Remote execution over independent stores and queued messages. The transport in this
//! standalone prototype is in-process; no existing Remora networking is wired here.
use crate::lifecycle::Worker;
use crate::task::{AssignedTask, DeterTask, TaskHandle, TaskPlan};
use crate::vdp::{LocalVdp, VersionedDependencyPassing};
use crate::{DeterRt, Error, ObjId, ObjectVersion, Planner, TransferStore, WorkerId};
use dashmap::DashMap;
use rustc_hash::FxBuildHasher;
use std::sync::Arc;
use tokio::sync::mpsc::{self, UnboundedSender};
use tokio::sync::oneshot;
use tokio::task::{JoinHandle, JoinSet};

/// Spawns a dispatched task on the worker that received it. It stands for the serialized
/// task and the address its completion returns to.
type Spawn<S> = Box<dyn FnOnce(Arc<Worker<S, RemoteVdp<S>>>) + Send>;

enum Message<S: TransferStore> {
    Task {
        plan: Arc<TaskPlan>,
        spawn: Spawn<S>,
    },
    Fetch {
        dependency: ObjectVersion,
        destination: WorkerId,
    },
    Deliver {
        dependency: ObjectVersion,
        value: Option<S::Value>,
    },
}

type Network<S> = Arc<Vec<UnboundedSender<Message<S>>>>;

fn send<S: TransferStore>(network: &Network<S>, to: WorkerId, message: Message<S>) {
    network[to]
        .send(message)
        .unwrap_or_else(|_| panic!("worker {to} stopped"));
}

/// Requests an input held at another worker, then waits locally. Object data never goes
/// through wait/signal.
pub struct RemoteVdp<S: TransferStore> {
    id: WorkerId,
    local: LocalVdp,
    store: Arc<S>,
    /// Inputs of this worker's tasks that another worker holds, as their plans arrived.
    sources: DashMap<ObjectVersion, WorkerId, FxBuildHasher>,
    network: Network<S>,
}

impl<S: TransferStore> RemoteVdp<S> {
    async fn fetch(&self, dependency: ObjectVersion, destination: WorkerId) {
        // A request can precede its producer. This wait consumes source-side readiness.
        self.local.wait(dependency).await;
        let value = self.store.remove(dependency.object);
        let deliver = Message::Deliver { dependency, value };
        send(&self.network, destination, deliver);
    }

    fn deliver(&self, dependency: ObjectVersion, value: Option<S::Value>) {
        self.store.install(dependency.object, value);
        self.local.signal(dependency);
    }
}

impl<S: TransferStore> VersionedDependencyPassing for RemoteVdp<S> {
    async fn wait(&self, dependency: ObjectVersion) {
        if let Some((_, source)) = self.sources.remove(&dependency) {
            let destination = self.id;
            let fetch = Message::Fetch {
                dependency,
                destination,
            };
            send(&self.network, source, fetch);
        }
        self.local.wait(dependency).await;
    }
    fn signal(&self, dependency: ObjectVersion) {
        self.local.signal(dependency);
    }
}

/// One independent store per worker. An input held elsewhere is fetched before it is ready.
pub struct Remote<S: TransferStore> {
    network: Network<S>,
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
        let mut handlers = Vec::new();
        for ((id, store), mut inbox) in stores.into_iter().enumerate().zip(receivers) {
            let objects: Vec<_> = owners.iter().filter(|o| o.1 == id).map(|o| o.0).collect();
            let store = Arc::new(store);
            let vdp = RemoteVdp {
                id,
                local: LocalVdp::initial(&objects),
                store: store.clone(),
                sources: DashMap::default(),
                network: network.clone(),
            };
            let worker = Arc::new(Worker { store, vdp });
            handlers.push(tokio::spawn(async move {
                let mut transfers = JoinSet::new();
                loop {
                    tokio::select! {
                        message = inbox.recv() => match message {
                            Some(Message::Task { plan, spawn }) => {
                                for dep in &plan.dependencies {
                                    if let Some(source) = dep.source {
                                        worker.vdp.sources.insert(dep.input, source);
                                    }
                                }
                                spawn(worker.clone());
                            }
                            Some(Message::Fetch { dependency, destination }) => {
                                let worker = worker.clone();
                                transfers.spawn(async move { worker.vdp.fetch(dependency, destination).await; });
                            }
                            Some(Message::Deliver { dependency, value }) => worker.vdp.deliver(dependency, value),
                            None => break,
                        },
                        result = transfers.join_next(), if !transfers.is_empty() => {
                            result.unwrap().expect("dependency transfer failed");
                        }
                    }
                }
            }));
        }
        Ok((Self { network, handlers }, planner))
    }
}

impl<S: TransferStore<Value = T::Value>, T: DeterTask> DeterRt<T> for Remote<S> {
    /// Send the task to its worker, which records the plan's sources and spawns it on its own
    /// executor threads.
    fn dispatch(&self, job: AssignedTask<T>) -> TaskHandle<T> {
        let (done, completion) = oneshot::channel();
        let plan = job.plan.clone();
        let to = plan.worker;
        let spawn: Spawn<S> = Box::new(move |worker| worker.spawn(job, done));
        send(&self.network, to, Message::Task { plan, spawn });
        TaskHandle(completion)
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
