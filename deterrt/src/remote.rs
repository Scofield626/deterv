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

/// The two messages of a transfer. `None` carries an absent object.
enum Message<V> {
    Fetch(ObjectVersion),
    Deliver(ObjectVersion, Option<V>),
}

/// Spawns a dispatched task on the worker that received it. It stands for the serialized
/// task and the address its completion returns to.
type Spawn<S> = Box<dyn FnOnce(Arc<Worker<S, RemoteVdp<S>>>) + Send>;

/// What a worker's inbox receives.
enum Inbound<S: TransferStore> {
    /// A dispatched task with its plan.
    Task(Arc<TaskPlan>, Spawn<S>),
    /// A transfer message and the worker that sent it.
    Transfer(WorkerId, Message<S::Value>),
}

type Network<S> = Arc<Vec<UnboundedSender<Inbound<S>>>>;

fn send<S: TransferStore>(network: &Network<S>, to: WorkerId, inbound: Inbound<S>) {
    network[to]
        .send(inbound)
        .unwrap_or_else(|_| panic!("worker {to} stopped"));
}

/// Wraps the local backend: requests an input held at another worker, then waits locally.
/// Object data never goes through wait/signal.
pub struct RemoteVdp<S: TransferStore> {
    id: WorkerId,
    local: LocalVdp,
    store: Arc<S>,
    /// Inputs of this worker's tasks that another worker holds, as their plans arrived.
    sources: DashMap<ObjectVersion, WorkerId, FxBuildHasher>,
    network: Network<S>,
}

impl<S: TransferStore> RemoteVdp<S> {
    fn send(&self, to: WorkerId, message: Message<S::Value>) {
        send(&self.network, to, Inbound::Transfer(self.id, message));
    }

    /// Source end of a transfer: production precedes export. The request can precede its
    /// producer; this wait consumes source-side readiness.
    async fn fetch(&self, from: WorkerId, dependency: ObjectVersion) {
        self.local.wait(dependency).await;
        let value = self.store.remove(dependency.object);
        self.send(from, Message::Deliver(dependency, value));
    }

    /// Destination end of a transfer: installation precedes readiness.
    fn deliver(&self, dependency: ObjectVersion, value: Option<S::Value>) {
        self.store.install(dependency.object, value);
        self.local.signal(dependency);
    }
}

impl<S: TransferStore> VersionedDependencyPassing for RemoteVdp<S> {
    async fn wait(&self, dependency: ObjectVersion) {
        if let Some((_, source)) = self.sources.remove(&dependency) {
            self.send(source, Message::Fetch(dependency));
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
                        inbound = inbox.recv() => match inbound {
                            Some(Inbound::Task(plan, spawn)) => {
                                for dep in &plan.dependencies {
                                    if let Some(source) = dep.source {
                                        worker.vdp.sources.insert(dep.input, source);
                                    }
                                }
                                spawn(worker.clone());
                            }
                            // A Fetch may wait for a producer that is not dispatched yet, so
                            // it runs as its own task; a Deliver never waits.
                            Some(Inbound::Transfer(from, Message::Fetch(dependency))) => {
                                let worker = worker.clone();
                                transfers.spawn(async move { worker.vdp.fetch(from, dependency).await });
                            }
                            Some(Inbound::Transfer(_, Message::Deliver(dependency, value))) => {
                                worker.vdp.deliver(dependency, value)
                            }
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
        send(&self.network, to, Inbound::Task(plan, spawn));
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
