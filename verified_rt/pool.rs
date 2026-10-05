//! Worker threads with Tokio local executors and explicit completion contracts.
//!
//! Verus currently crashes when a verified future must satisfy `Send` (#2323).
//! Workers therefore receive `Send` factories and create futures on their own
//! thread. Each local executor suspends dependency waits without parking its worker.
use std::future::Future;
use std::pin::Pin;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::thread::{self, JoinHandle};

use vstd::future::*;
use vstd::prelude::*;

verus! {

/// A named future type lets Verus specify a factory closure's return value.
/// Its future stays on the worker that constructs it; it need not be `Send`.
#[verifier::external_body]
#[verifier::reject_recursive_types(T)]
pub struct LocalFuture<T> {
    future: Pin<Box<dyn Future<Output = T>>>,
}

impl<T> LocalFuture<T> {
    pub uninterp spec fn predicate(&self, value: T) -> bool;

    #[verifier::external_body]
    pub fn new<F: Future<Output = T> + 'static>(future: F) -> (result: Self)
        ensures
            forall|value: T| #[trigger]
                result.predicate(value) ==> future.awaited() && value == future@,
    {
        Self { future: Box::pin(future) }
    }
}

#[verifier::external_body]
pub struct TrustedPool {
    senders: Vec<tokio::sync::mpsc::UnboundedSender<BoxedTask>>,
    workers: Vec<JoinHandle<()>>,
    next: AtomicUsize,
}

/// Dropping this handle detaches its task; it does not cancel it.
#[verifier::external_body]
#[verifier::reject_recursive_types(T)]
pub struct PoolHandle<T> {
    rx: tokio::sync::oneshot::Receiver<Result<T, String>>,
}

impl<T> PoolHandle<T> {
    pub uninterp spec fn predicate(&self, value: T) -> bool;

    #[verifier::external_body]
    pub async fn join_async(self) -> (result: Result<T, String>)
        ensures
            match result {
                Ok(value) => self.predicate(value),
                Err(_) => true,
            },
    {
        self.rx.await .unwrap_or_else(|_| Err("worker dropped result sender".to_owned()))
    }

    /// Wait from a synchronous coordinator, outside any Tokio runtime.
    #[verifier::external_body]
    pub fn join(self) -> (result: Result<T, String>)
        ensures
            match result {
                Ok(value) => self.predicate(value),
                Err(_) => true,
            },
    {
        self.rx.blocking_recv().unwrap_or_else(|_| Err("worker dropped result sender".to_owned()))
    }
}

pub assume_specification<F, T>[ TrustedPool::submit ](pool: &TrustedPool, factory: F) -> (handle:
    PoolHandle<T>) where F: FnOnce() -> LocalFuture<T> + Send + 'static, T: Send + 'static
    requires
        factory.requires(()),
    ensures
        forall|value: T| #[trigger]
            handle.predicate(value) ==> exists|future: LocalFuture<T>|
                factory.ensures((), future) && #[trigger] future.predicate(value),
;

pub assume_specification<F, T>[ TrustedPool::submit_detached ](
    pool: &TrustedPool,
    factory: F,
) where F: FnOnce() -> LocalFuture<T> + Send + 'static, T: 'static
    requires
        factory.requires(()),
;

/// Drive terminal permit collection on the coordinator, never on a worker.
#[verifier::external_body]
pub fn block_on<F: Future>(future: F) -> (result: F::Output)
    ensures
        future.awaited(),
        result == future@,
{
    tokio::runtime::Builder::new_current_thread().build().expect(
        "failed to create coordinator runtime",
    ).block_on(future)
}

} // verus!
type BoxedTask = Box<dyn FnOnce(&tokio_util::task::TaskTracker) + Send + 'static>;

#[verifier::external]
impl TrustedPool {
    pub fn new(num_threads: usize) -> Self {
        assert!(
            num_threads > 0,
            "TrustedPool requires at least one worker thread"
        );
        let mut senders = Vec::with_capacity(num_threads);
        let mut workers = Vec::with_capacity(num_threads);
        for _ in 0..num_threads {
            let (tx, mut rx) = tokio::sync::mpsc::unbounded_channel::<BoxedTask>();
            senders.push(tx);
            workers.push(thread::spawn(move || {
                let runtime = tokio::runtime::Builder::new_current_thread()
                    .build()
                    .expect("failed to create worker runtime");
                let tasks = tokio_util::task::TaskTracker::new();
                tokio::task::LocalSet::new().block_on(&runtime, async {
                    while let Some(factory) = rx.recv().await {
                        // A panicking factory must not kill the worker or strand its queue.
                        let _ = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
                            factory(&tasks);
                        }));
                    }
                    tasks.close();
                    tasks.wait().await;
                });
            }));
        }
        Self {
            senders,
            workers,
            next: AtomicUsize::new(0),
        }
    }

    pub fn submit<F, T>(&self, factory: F) -> PoolHandle<T>
    where
        F: FnOnce() -> LocalFuture<T> + Send + 'static,
        T: Send + 'static,
    {
        let (tx, rx) = tokio::sync::oneshot::channel();
        self.enqueue(Box::new(move |tasks| {
            let future = factory();
            tasks.spawn_local(async move {
                let result = tokio::task::spawn_local(future.future)
                    .await
                    .map_err(|error| error.to_string());
                let _ = tx.send(result);
            });
        }));
        PoolHandle { rx }
    }

    pub fn submit_detached<F, T>(&self, factory: F)
    where
        F: FnOnce() -> LocalFuture<T> + Send + 'static,
        T: 'static,
    {
        self.enqueue(Box::new(move |tasks| {
            let future = factory();
            tasks.spawn_local(future.future);
        }));
    }

    fn enqueue(&self, task: BoxedTask) {
        let worker = self.next.fetch_add(1, Ordering::Relaxed) % self.senders.len();
        self.senders[worker].send(task).expect("worker stopped");
    }

    /// Drain every worker's queue and futures before joining its thread.
    /// Failed predecessors can leave successors pending indefinitely.
    pub fn shutdown(self) {
        drop(self.senders);
        for worker in self.workers {
            worker.join().expect("worker panicked");
        }
    }
}
