//! Remote execution over independent stores: a dispatcher, as Remora's primary, and one worker
//! per store, as a Remora proxy. Messages go over in-process Tokio channels: no TCP and no
//! serialization.
use crate::placement::{Placement, Placer};
use crate::planner::Planner;
use crate::task::{Completion, DeterTask, TaskHandle, TaskPlan};
use crate::vdp::{LocalVdp, VersionedDependencyPassing};
use crate::{CommitStore, DeterRt, Error, Node, ObjectVersion, Worker, WorkerId};
use std::marker::PhantomData;
use std::sync::Arc;
use tokio::sync::mpsc::{self, Receiver, Sender, UnboundedReceiver, UnboundedSender};
use tokio::sync::oneshot;
use tokio::task::JoinHandle;

const CHANNEL_SIZE: usize = 100_000;

/// The dispatcher of one independent store per worker. It holds no store. Join dispatched
/// tasks before dropping it: dropping stops the workers' handlers.
pub struct Remote<S, T: DeterTask> {
    planner: Planner,
    placer: Placer,
    /// Each worker's queue of dispatched tasks, in log order.
    tasks: Vec<UnboundedSender<Dispatched<T>>>,
    handlers: Vec<JoinHandle<()>>,
    /// The workers' store type.
    stores: PhantomData<fn() -> S>,
}

impl<S: CommitStore<Value = T::Value>, T: DeterTask> Remote<S, T> {
    /// Worker IDs are store indices. Every store must start with the same objects, with no
    /// out-of-band writes. Call inside a Tokio runtime; this starts the workers' handlers.
    pub fn new(stores: Vec<Arc<S>>, placement: Placement) -> Self {
        assert!(!stores.is_empty(), "a remote runtime needs a worker");
        let (network, inboxes): (Vec<_>, Vec<_>) =
            stores.iter().map(|_| mpsc::channel(CHANNEL_SIZE)).unzip();
        let network = Arc::new(network);
        let (mut tasks, mut handlers) = (Vec::new(), Vec::new());
        for ((id, store), inbox) in stores.into_iter().enumerate().zip(inboxes) {
            let (sender, dispatched) = mpsc::unbounded_channel();
            let worker = Node::remote(id, store, network.clone());
            tasks.push(sender);
            handlers.extend(worker.start(dispatched, inbox));
        }
        Self {
            planner: Planner::default(),
            placer: Placer::new(tasks.len(), placement),
            tasks,
            handlers,
            stores: PhantomData,
        }
    }
}

impl<S: CommitStore<Value = T::Value>, T: DeterTask> DeterRt<T> for Remote<S, T> {
    type Worker = Node<S, RemoteVdp<S::Value>>;

    fn assign_versions(&mut self, task: &T) -> Result<Arc<TaskPlan>, Error> {
        let mut plan = self.planner.assign_versions(task.accesses())?;
        self.placer.place(&mut plan);
        Ok(Arc::new(plan))
    }

    /// Put the task and its plan on its worker's queue.
    fn send(&mut self, plan: Arc<TaskPlan>, task: T) -> TaskHandle<T> {
        self.planner.send(&plan);
        let (done, completion) = oneshot::channel();
        let to = plan.worker;
        if self.tasks[to].send((plan, task, done)).is_err() {
            panic!("worker {to} stopped");
        }
        TaskHandle(completion)
    }
}

impl<S, T: DeterTask> Drop for Remote<S, T> {
    fn drop(&mut self) {
        // A transfer handler holds a sender to its own inbox, so it never ends on its own.
        for handler in &self.handlers {
            handler.abort();
        }
    }
}

/// A task and its plan as they reach the worker, and where its completion returns.
type Dispatched<T> = (
    Arc<TaskPlan>,
    T,
    oneshot::Sender<Result<Completion<T>, Error>>,
);

/// Each worker's sender for transfers, indexed by worker ID.
type Network<V> = Arc<Vec<Sender<Message<V>>>>;

/// Sent between workers. `None` carries an absent object.
enum Message<V> {
    /// Asks for this version, to be delivered to the given worker.
    Fetch(WorkerId, ObjectVersion),
    Deliver(ObjectVersion, Option<V>),
}

/// A remote worker. Its VDP requests inputs from other workers; these methods receive the
/// dispatcher's tasks and answer the other workers' requests.
impl<S: CommitStore> Node<S, RemoteVdp<S::Value>> {
    fn remote(id: WorkerId, store: Arc<S>, network: Network<S::Value>) -> Arc<Self> {
        let vdp = RemoteVdp {
            id,
            local: LocalVdp::default(),
            network,
        };
        Arc::new(Node { store, vdp })
    }

    /// Start the worker's two loops, as a Remora proxy has: tasks from the dispatcher, and
    /// transfers from other workers.
    fn start<T: DeterTask<Value = S::Value>>(
        self: Arc<Self>,
        tasks: UnboundedReceiver<Dispatched<T>>,
        inbox: Receiver<Message<S::Value>>,
    ) -> [JoinHandle<()>; 2] {
        let tasks = tokio::spawn(self.clone().receive_tasks(tasks));
        let transfers = tokio::spawn(self.receive_transfers(inbox));
        [tasks, transfers]
    }

    /// Spawn each dispatched task and send its completion back.
    async fn receive_tasks<T: DeterTask<Value = S::Value>>(
        self: Arc<Self>,
        mut tasks: UnboundedReceiver<Dispatched<T>>,
    ) {
        while let Some((plan, task, done)) = tasks.recv().await {
            let worker = self.clone();
            tokio::spawn(async move { done.send(worker.run_task(plan, task).await) });
        }
    }

    /// A Fetch may wait for a producer that has not run yet, so it runs as its own task. A
    /// Deliver never waits.
    async fn receive_transfers(self: Arc<Self>, mut inbox: Receiver<Message<S::Value>>) {
        while let Some(message) = inbox.recv().await {
            match message {
                Message::Fetch(from, dependency) => {
                    tokio::spawn(self.clone().fetch(from, dependency));
                }
                Message::Deliver(dependency, value) => self.deliver(dependency, value),
            }
        }
    }

    /// At the source: wait until `dependency` is produced here, then send `from` a copy. Send
    /// nothing if the store holds another version; the requester stays waiting.
    async fn fetch(self: Arc<Self>, from: WorkerId, dependency: ObjectVersion) {
        self.vdp.local.wait(dependency, None).await;
        let (version, value) = self.store.read(dependency.object);
        if version == dependency.version {
            let copy = Message::Deliver(dependency, value);
            self.vdp.send(from, copy).await;
        }
    }

    /// At the requester: store the copy, then signal locally.
    fn deliver(&self, dependency: ObjectVersion, value: Option<S::Value>) {
        self.store.commit(&[(dependency, value)]);
        self.vdp.local.signal(dependency);
    }
}

/// Requests an input produced at another worker, then waits locally. Object data never goes
/// through wait/signal.
pub struct RemoteVdp<V> {
    id: WorkerId,
    local: LocalVdp,
    network: Network<V>,
}

impl<V: Send + 'static> RemoteVdp<V> {
    async fn send(&self, to: WorkerId, message: Message<V>) {
        if self.network[to].send(message).await.is_err() {
            panic!("worker {to} stopped");
        }
    }
}

impl<V: Send + 'static> VersionedDependencyPassing for RemoteVdp<V> {
    async fn wait(&self, dependency: ObjectVersion, source: Option<WorkerId>) {
        if let Some(source) = source {
            self.send(source, Message::Fetch(self.id, dependency)).await;
        }
        self.local.wait(dependency, None).await;
    }
    fn signal(&self, dependency: ObjectVersion) {
        self.local.signal(dependency);
    }
}
