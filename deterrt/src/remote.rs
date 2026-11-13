//! Remote execution over independent stores: a dispatcher, as Remora's primary, and one worker
//! per store, as a Remora proxy. They exchange messages over Remora's ported TCP networking.
use crate::placement::{Placement, Placer};
use crate::planner::Planner;
use crate::task::{Completion, DeterTask, Object, TaskHandle, TaskPlan};
use crate::vdp::{LocalVdp, VersionedDependencyPassing};
use crate::{CommitStore, DeterRt, Error, Node, ObjectVersion, ProxyInfo, Worker, WorkerId};
use dashmap::DashMap;
use deterv::distributed::unverified::networking::{client::NetworkClient, server::NetworkServer};
use deterv::distributed::unverified::DEFAULT_CHANNEL_SIZE;
use futures_util::FutureExt;
use serde::de::DeserializeOwned;
use serde::{Deserialize, Serialize};
use std::marker::PhantomData;
use std::net::SocketAddr;
use std::panic::AssertUnwindSafe;
use std::sync::Arc;
use tokio::sync::mpsc::{self, Receiver, Sender, UnboundedSender};
use tokio::sync::oneshot;

/// A message type that crosses the network.
pub trait Wire: Serialize + DeserializeOwned + Send + 'static {}
impl<M: Serialize + DeserializeOwned + Send + 'static> Wire for M {}

/// The dispatcher of one independent store per worker. It holds no store.
pub struct Remote<S, T: DeterTask> {
    planner: Planner,
    placer: Placer,
    /// Each worker's connection, which takes its dispatched tasks in log order. Unbounded, as
    /// `send` does not wait; a caller bounds the tasks in flight by joining them.
    tasks: Vec<UnboundedSender<Dispatched<T>>>,
    /// Where each sent task's completion returns, until its worker replies.
    pending: Pending<T>,
    /// The workers' store type.
    stores: PhantomData<fn() -> S>,
}

impl<S: CommitStore<Value = T::Value>, T: DeterTask + Wire> Remote<S, T>
where
    T::Value: Wire,
    T::Output: Wire,
{
    /// Connect to each worker that `serve` started at `workers`; worker IDs are indices in it.
    /// Call inside a Tokio runtime.
    pub fn new(workers: &[ProxyInfo], placement: Placement) -> Self {
        assert!(!workers.is_empty(), "a remote runtime needs a worker");
        let (replies, completions) = mpsc::channel(DEFAULT_CHANNEL_SIZE);
        let connect =
            |worker: &ProxyInfo| connect_unbounded(worker.listen_primary_address, &replies);
        let pending = Pending::<T>::default();
        tokio::spawn(complete(completions, pending.clone()));
        Self {
            planner: Planner::default(),
            placer: Placer::new(workers.len(), placement),
            tasks: workers.iter().map(connect).collect(),
            pending,
            stores: PhantomData,
        }
    }

    /// Start worker `id` of `workers` on `store`, as a Remora proxy: it takes tasks from the
    /// dispatcher at its primary address and transfers from other workers at its proxy address.
    /// Every store must start with the same objects, with no out-of-band writes. Call inside a
    /// Tokio runtime.
    pub fn serve(id: WorkerId, store: Arc<S>, workers: &[ProxyInfo]) {
        // Other workers send nothing back on these connections.
        let unused = mpsc::channel::<()>(1).0;
        let peer = |(peer, worker): (WorkerId, &ProxyInfo)| {
            (peer != id).then(|| connect(worker.listen_proxy_address, unused.clone()))
        };
        let network = Arc::new(workers.iter().enumerate().map(peer).collect());
        let vdp = RemoteVdp {
            id,
            local: LocalVdp::default(),
            network,
        };
        let worker = Arc::new(Node { store, vdp });
        let peers = listen::<_, ()>(workers[id].listen_proxy_address);
        tokio::spawn(worker.clone().receive_transfers(peers));
        tokio::spawn(worker.receive_tasks::<T>(listen(workers[id].listen_primary_address)));
    }
}

impl<S: CommitStore<Value = T::Value>, T: DeterTask + Wire> DeterRt<T> for Remote<S, T>
where
    T::Value: Wire,
    T::Output: Wire,
{
    type Worker = Node<S, RemoteVdp<S::Value>>;

    fn assign_versions(&mut self, task: &T) -> Result<Arc<TaskPlan>, Error> {
        let mut plan = self.planner.assign_versions(task.accesses())?;
        self.placer.place(&mut plan);
        Ok(Arc::new(plan))
    }

    /// Send the task and its plan on its worker's connection.
    fn send(&mut self, plan: Arc<TaskPlan>, task: T) -> TaskHandle<T> {
        self.planner.send(&plan);
        let (done, completion) = oneshot::channel();
        self.pending.insert(plan.invocation, (plan.clone(), done));
        let to = plan.worker;
        if self.tasks[to].send((plan, task)).is_err() {
            panic!("worker {to}'s connection closed");
        }
        TaskHandle(completion)
    }
}

/// A task and its plan as they reach the worker.
type Dispatched<T> = (Arc<TaskPlan>, T);

/// A task's output and new state as they return to the dispatcher, under its log position.
type Completed<T> = (
    u64,
    Result<
        (
            <T as DeterTask>::Output,
            Vec<Object<<T as DeterTask>::Value>>,
        ),
        Error,
    >,
);

/// Each sent task's plan and where its completion returns, until its worker replies.
type Pending<T> = Arc<DashMap<u64, (Arc<TaskPlan>, oneshot::Sender<Result<Completion<T>, Error>>)>>;

/// At the dispatcher: hand each completion, with the plan the dispatcher kept, to the task's
/// handle.
async fn complete<T: DeterTask>(mut completions: Receiver<Completed<T>>, pending: Pending<T>) {
    while let Some((invocation, result)) = completions.recv().await {
        if let Some((_, (plan, done))) = pending.remove(&invocation) {
            let completion = |(output, new_state)| Completion {
                plan,
                output,
                new_state,
            };
            let _ = done.send(result.map(completion));
        }
    }
}

/// A connection to the server at `address`: the sender of messages to it. Its replies go to
/// `replies`.
fn connect<I: Wire, O: Wire>(address: SocketAddr, replies: Sender<I>) -> Sender<O> {
    let (sender, outgoing) = mpsc::channel(DEFAULT_CHANNEL_SIZE);
    NetworkClient::new(address, replies, outgoing).spawn();
    sender
}

/// `connect`, but sending never waits: a task moves the messages onto the connection.
fn connect_unbounded<I: Wire, O: Wire>(
    address: SocketAddr,
    replies: &Sender<I>,
) -> UnboundedSender<O> {
    let (sender, mut queue) = mpsc::unbounded_channel();
    let connection = connect(address, replies.clone());
    tokio::spawn(async move {
        while let Some(message) = queue.recv().await {
            if connection.send(message).await.is_err() {
                return;
            }
        }
    });
    sender
}

/// A server at `address`: each client's reply sender as it connects, and the messages from all
/// clients.
fn listen<I: Wire, O: Wire>(address: SocketAddr) -> (Receiver<Sender<O>>, Receiver<I>) {
    let (connected, clients) = mpsc::channel(DEFAULT_CHANNEL_SIZE);
    let (incoming, messages) = mpsc::channel(DEFAULT_CHANNEL_SIZE);
    NetworkServer::new(address, connected, incoming).spawn();
    (clients, messages)
}

/// Each other worker's connection for transfers, indexed by worker ID; `None` at the worker's
/// own ID.
type Network<V> = Arc<Vec<Option<Sender<Message<V>>>>>;

/// Sent between workers. `None` carries an absent object.
#[derive(Serialize, Deserialize)]
enum Message<V> {
    /// Asks for this version, to be delivered to the given worker.
    Fetch(WorkerId, ObjectVersion),
    Deliver(ObjectVersion, Option<V>),
}

/// A remote worker. Its VDP requests inputs from other workers; these methods receive the
/// dispatcher's tasks and answer the other workers' requests.
impl<S: CommitStore> Node<S, RemoteVdp<S::Value>>
where
    S::Value: Wire,
{
    /// Spawn each dispatched task and send its completion back to the dispatcher; a task that
    /// panics completes with `TaskFailed`.
    async fn receive_tasks<T: DeterTask<Value = S::Value> + Wire>(
        self: Arc<Self>,
        (mut dispatcher, mut tasks): (Receiver<Sender<Completed<T>>>, Receiver<Dispatched<T>>),
    ) where
        T::Output: Wire,
    {
        let Some(replies) = dispatcher.recv().await else {
            return;
        };
        while let Some((plan, task)) = tasks.recv().await {
            let (worker, replies) = (self.clone(), replies.clone());
            tokio::spawn(async move {
                let invocation = plan.invocation;
                let run = AssertUnwindSafe(worker.run_task(plan, task)).catch_unwind();
                let result = run.await.unwrap_or(Err(Error::TaskFailed));
                let result = result.map(|done| (done.output, done.new_state));
                let _ = replies.send((invocation, result)).await;
            });
        }
    }

    /// A Fetch may wait for a producer that has not run yet, so it runs as its own task. A
    /// Deliver never waits. Holding `_peers` keeps the server accepting.
    async fn receive_transfers(
        self: Arc<Self>,
        (_peers, mut inbox): (Receiver<Sender<()>>, Receiver<Message<S::Value>>),
    ) {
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

impl<V: Wire> RemoteVdp<V> {
    async fn send(&self, to: WorkerId, message: Message<V>) {
        let peer = self.network[to]
            .as_ref()
            .expect("a worker never sends to itself");
        if peer.send(message).await.is_err() {
            panic!("worker {to} stopped");
        }
    }
}

impl<V: Wire> VersionedDependencyPassing for RemoteVdp<V> {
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
