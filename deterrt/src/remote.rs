//! Remote execution over independent stores: a dispatcher, as Remora's primary, and one worker
//! per store, as a Remora proxy. Messages go over in-process Tokio channels: no TCP and no
//! serialization.
use crate::placement::{Placement, Placer};
use crate::planner::Planner;
use crate::task::{Assigned, Completion, DeterTask, Sent, TaskHandle, TaskPlanStaged};
use crate::vdp::{LocalVdp, VersionedDependencyPassing};
use crate::{CommitStore, DeterRt, Error, Node, ObjectVersion, Worker, WorkerId};
use dashmap::DashMap;
use rustc_hash::FxBuildHasher;
use std::collections::HashMap;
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
        let placer = Placer {
            workers: stores.len(),
            policy: placement,
            producers: HashMap::new(),
        };
        let (network, inboxes): (Vec<_>, Vec<_>) =
            stores.iter().map(|_| mpsc::channel(CHANNEL_SIZE)).unzip();
        let network = Arc::new(network);
        let (mut tasks, mut handlers) = (Vec::new(), Vec::new());
        for ((id, store), inbox) in stores.into_iter().enumerate().zip(inboxes) {
            let (sender, dispatched) = mpsc::unbounded_channel();
            tasks.push(sender);
            handlers.extend(serve(id, store, network.clone(), dispatched, inbox));
        }
        Self {
            planner: Planner::default(),
            placer,
            tasks,
            handlers,
            stores: PhantomData,
        }
    }
}

impl<S: CommitStore<Value = T::Value>, T: DeterTask> DeterRt<T> for Remote<S, T> {
    type Worker = Node<S, RemoteVdp<S::Value>>;

    fn assign_versions(&mut self, task: &T) -> Result<TaskPlanStaged<Assigned>, Error> {
        let mut plan = self.planner.assign_versions(task.accesses())?;
        self.placer.place(&mut plan);
        Ok(TaskPlanStaged::new(plan))
    }

    /// Put the task and its plan on its worker's queue.
    fn send(&mut self, plan: TaskPlanStaged<Assigned>, task: T) -> TaskHandle<T> {
        let plan = self.planner.send(plan);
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
    TaskPlanStaged<Sent>,
    T,
    oneshot::Sender<Result<Completion<T>, Error>>,
);

/// Sent between workers. `None` carries an absent object.
enum Message<V> {
    /// Asks for this version, to be delivered to the given worker.
    Fetch(WorkerId, ObjectVersion),
    Deliver(ObjectVersion, Option<V>),
}

/// Start one worker's two handlers, as a Remora proxy has: tasks from the dispatcher, and
/// transfers from other workers.
fn serve<S: CommitStore, T: DeterTask<Value = S::Value>>(
    id: WorkerId,
    store: Arc<S>,
    network: Arc<Vec<Sender<Message<S::Value>>>>,
    mut tasks: UnboundedReceiver<Dispatched<T>>,
    mut inbox: Receiver<Message<S::Value>>,
) -> [JoinHandle<()>; 2] {
    let vdp = RemoteVdp {
        id,
        local: LocalVdp::default(),
        sources: DashMap::default(),
        network,
    };
    let worker = Arc::new(Node { store, vdp });
    let target = worker.clone();
    // Record the plan's sources, then spawn the task.
    let tasks = tokio::spawn(async move {
        while let Some((plan, task, done)) = tasks.recv().await {
            for dep in &plan.dependencies {
                if let Some(source) = dep.source {
                    target.vdp.sources.insert(dep.input, source);
                }
            }
            let worker = target.clone();
            tokio::spawn(async move { done.send(worker.run_task(plan, task).await) });
        }
    });
    let transfers = tokio::spawn(async move {
        while let Some(message) = inbox.recv().await {
            match message {
                // At the source: wait until the version is produced here, then send a copy. Send
                // nothing if the store holds another version; the requester stays waiting. It
                // runs as its own task, so it can wait for a producer that has not run yet.
                Message::Fetch(from, dependency) => {
                    let worker = worker.clone();
                    tokio::spawn(async move {
                        worker.vdp.local.wait(dependency).await;
                        let (version, value) = worker.store.read(dependency.object);
                        if version == dependency.version {
                            let copy = Message::Deliver(dependency, value);
                            worker.vdp.send(from, copy).await;
                        }
                    });
                }
                // At the requester: store the copy, then signal locally.
                Message::Deliver(dependency, value) => {
                    worker.store.commit(&[(dependency, value)]);
                    worker.vdp.local.signal(dependency);
                }
            }
        }
    });
    [tasks, transfers]
}

/// Requests an input produced at another worker, then waits locally. Object data never goes
/// through wait/signal.
pub struct RemoteVdp<V> {
    id: WorkerId,
    local: LocalVdp,
    /// Inputs of this worker's tasks that another worker produces, as their plans arrived.
    sources: DashMap<ObjectVersion, WorkerId, FxBuildHasher>,
    network: Arc<Vec<Sender<Message<V>>>>,
}

impl<V: Send + 'static> RemoteVdp<V> {
    async fn send(&self, to: WorkerId, message: Message<V>) {
        if self.network[to].send(message).await.is_err() {
            panic!("worker {to} stopped");
        }
    }
}

impl<V: Send + 'static> VersionedDependencyPassing for RemoteVdp<V> {
    async fn wait(&self, dependency: ObjectVersion) {
        if let Some((_, source)) = self.sources.remove(&dependency) {
            self.send(source, Message::Fetch(self.id, dependency)).await;
        }
        self.local.wait(dependency).await;
    }
    fn signal(&self, dependency: ObjectVersion) {
        self.local.signal(dependency);
    }
}
