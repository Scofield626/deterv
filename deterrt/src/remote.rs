//! Remote execution over independent stores and queued Fetch/Deliver messages. The transport in
//! this standalone prototype is in-process; no existing Remora networking is wired here.
use crate::planner::Sources;
use crate::store::ResidentStore;
use crate::vdp::{LocalVdp, VersionedDependencyPassing};
use crate::{
    DeterRt, DeterTask, Error, ObjId, ObjectVersion, Planner, TransferStore, Worker, WorkerId,
};
use std::sync::Arc;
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

/// Requests an input held at another worker, then waits locally. Object data never goes
/// through wait/signal.
pub struct RemoteVdp<S: TransferStore> {
    id: WorkerId,
    local: LocalVdp,
    resident: Arc<ResidentStore<S>>,
    sources: Sources,
    network: Arc<Vec<UnboundedSender<Message<S::Value>>>>,
}

impl<S: TransferStore> RemoteVdp<S> {
    fn send(&self, to: WorkerId, message: Message<S::Value>) {
        self.network[to]
            .send(message)
            .unwrap_or_else(|_| panic!("worker {to} stopped"));
    }

    async fn fetch(&self, dependency: ObjectVersion, destination: WorkerId) {
        // A request can precede its producer. This wait consumes source-side readiness.
        self.local.wait(dependency).await;
        let value = self.resident.take(dependency);
        self.send(destination, Message::Deliver { dependency, value });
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
            let destination = self.id;
            self.send(
                source,
                Message::Fetch {
                    dependency,
                    destination,
                },
            );
        }
        self.local.wait(dependency).await;
    }
    fn signal(&self, dependency: ObjectVersion) {
        self.local.signal(dependency);
    }
}

/// One independent store per worker. An input held elsewhere is fetched before it is ready.
pub struct Remote<S: TransferStore> {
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
            let objects: Vec<_> = owners.iter().filter(|o| o.1 == id).map(|o| o.0).collect();
            let resident = Arc::new(ResidentStore::new(store, &objects));
            let dependencies = RemoteVdp {
                id,
                local: LocalVdp::initial(&objects),
                resident: resident.clone(),
                sources: planner.sources.clone(),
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
        Ok((Self { workers, handlers }, planner))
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

impl<S: TransferStore<Value = T::Value>, T: DeterTask> DeterRt<T> for Remote<S> {
    type Store = S;
    type Vdp = RemoteVdp<S>;
    fn workers(&self) -> &[Arc<Worker<S, RemoteVdp<S>>>] {
        &self.workers
    }
}
