//! Remote execution over independent stores and queued messages. The transport in this
//! standalone prototype is in-process; no existing Remora networking is wired here.
use crate::lifecycle::Worker;
use crate::planner::{Placement, Planner};
use crate::task::{DeterTask, TaskHandle, TaskPlan};
use crate::vdp::{LocalVdp, VersionedDependencyPassing};
use crate::{CommitStore, DeterRt, Error, ObjectVersion, WorkerId};
use dashmap::DashMap;
use rustc_hash::FxBuildHasher;
use std::sync::Arc;
use tokio::sync::mpsc::{self, Sender, UnboundedSender};
use tokio::sync::oneshot;
use tokio::task::JoinHandle;

const CHANNEL_SIZE: usize = 100_000;

/// Sent between workers, with the sender's ID. `None` carries an absent object.
enum Message<V> {
    Fetch(ObjectVersion),
    Deliver(ObjectVersion, Option<V>),
}

type Network<V> = Arc<Vec<Sender<(WorkerId, Message<V>)>>>;

/// Spawns a dispatched task on the worker that received it. It stands for the serialized
/// task and the address its completion returns to.
type Spawn<S> = Box<dyn FnOnce(Arc<Worker<S, RemoteVdp<S>>>) + Send>;

/// Requests an input produced at another worker, then waits locally. Object data never goes
/// through wait/signal.
pub struct RemoteVdp<S: CommitStore> {
    id: WorkerId,
    local: LocalVdp,
    store: Arc<S>,
    /// Inputs of this worker's tasks that another worker produces, as their plans arrived.
    sources: DashMap<ObjectVersion, WorkerId, FxBuildHasher>,
    network: Network<S::Value>,
}

impl<S: CommitStore> RemoteVdp<S> {
    async fn send(&self, to: WorkerId, message: Message<S::Value>) {
        if self.network[to].send((self.id, message)).await.is_err() {
            panic!("worker {to} stopped");
        }
    }

    /// Source end of a transfer: production precedes export. The request can precede its
    /// producer; this wait consumes source-side readiness. The source keeps its copy. If it
    /// holds another version, it sends nothing and the requester stays waiting.
    async fn fetch(&self, from: WorkerId, dependency: ObjectVersion) {
        self.local.wait(dependency).await;
        let (value, version) = self.store.read(dependency.object);
        if version == dependency.version {
            self.send(from, Message::Deliver(dependency, value)).await;
        }
    }

    /// Destination end of a transfer: installation precedes readiness.
    fn deliver(&self, dependency: ObjectVersion, value: Option<S::Value>) {
        self.store.commit(&[(dependency, value)]);
        self.local.signal(dependency);
    }
}

impl<S: CommitStore> VersionedDependencyPassing for RemoteVdp<S> {
    async fn wait(&self, dependency: ObjectVersion) {
        if let Some((_, source)) = self.sources.remove(&dependency) {
            self.send(source, Message::Fetch(dependency)).await;
        }
        self.local.wait(dependency).await;
    }
    fn signal(&self, dependency: ObjectVersion) {
        self.local.signal(dependency);
    }
}

/// One independent store per worker. An input produced elsewhere is fetched before it is
/// ready.
pub struct Remote<S: CommitStore> {
    planner: Planner,
    /// Each worker's queue of dispatched tasks, in log order.
    tasks: Vec<UnboundedSender<(Arc<TaskPlan>, Spawn<S>)>>,
    handlers: Vec<JoinHandle<()>>,
}

impl<S: CommitStore> Remote<S> {
    /// Worker IDs are store indices. Every store must start with the same objects, with no
    /// out-of-band writes. Call inside a Tokio runtime; this starts the workers' handlers.
    pub fn new(stores: Vec<S>, placement: Placement) -> Self {
        let planner = Planner::new(stores.len(), placement);
        let (network, inboxes): (Vec<_>, Vec<_>) =
            stores.iter().map(|_| mpsc::channel(CHANNEL_SIZE)).unzip();
        let network: Network<S::Value> = Arc::new(network);
        let (mut tasks, mut handlers) = (Vec::new(), Vec::new());
        for ((id, store), mut inbox) in stores.into_iter().enumerate().zip(inboxes) {
            let store = Arc::new(store);
            let vdp = RemoteVdp {
                id,
                local: LocalVdp::default(),
                store: store.clone(),
                sources: DashMap::default(),
                network: network.clone(),
            };
            let worker = Arc::new(Worker { store, vdp });
            let (sender, mut dispatched) = mpsc::unbounded_channel::<(_, Spawn<S>)>();
            tasks.push(sender);
            // Tasks from the dispatcher: record the plan's sources, then spawn.
            let receiver = worker.clone();
            handlers.push(tokio::spawn(async move {
                while let Some((plan, spawn)) = dispatched.recv().await {
                    let plan: Arc<TaskPlan> = plan;
                    for dep in &plan.dependencies {
                        if let Some(source) = dep.source {
                            receiver.vdp.sources.insert(dep.input, source);
                        }
                    }
                    spawn(receiver.clone());
                }
            }));
            // Transfers from other workers. A Fetch may wait for its producer, so it runs
            // as its own task; a Deliver never waits.
            handlers.push(tokio::spawn(async move {
                while let Some((from, message)) = inbox.recv().await {
                    match message {
                        Message::Fetch(dependency) => {
                            let worker = worker.clone();
                            tokio::spawn(async move { worker.vdp.fetch(from, dependency).await });
                        }
                        Message::Deliver(dependency, value) => {
                            worker.vdp.deliver(dependency, value)
                        }
                    }
                }
            }));
        }
        Self {
            planner,
            tasks,
            handlers,
        }
    }
}

impl<S: CommitStore<Value = T::Value>, T: DeterTask> DeterRt<T> for Remote<S> {
    /// Send the task and its plan to its worker, which records the plan's sources and spawns
    /// the task on its own executor threads.
    fn dispatch(&mut self, task: T) -> Result<TaskHandle<T>, Error> {
        let job = self.planner.register(task)?;
        let (done, completion) = oneshot::channel();
        let plan = job.plan.clone();
        let to = plan.worker;
        let spawn: Spawn<S> = Box::new(move |worker| worker.spawn(job, done));
        if self.tasks[to].send((plan, spawn)).is_err() {
            panic!("worker {to} stopped");
        }
        Ok(TaskHandle(completion))
    }
}

impl<S: CommitStore> Drop for Remote<S> {
    fn drop(&mut self) {
        // Drop only after joining dispatched work.
        for handler in &self.handlers {
            handler.abort();
        }
    }
}
