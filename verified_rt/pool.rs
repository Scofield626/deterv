//! Worker threads with Tokio local executors and explicit completion contracts.
//!
//! Verus currently crashes when a verified future must satisfy `Send` (#2323).
//! Workers therefore receive `Send` factories and create futures on their own
//! thread. Each local executor suspends dependency waits without parking its worker.
use std::future::Future;
use std::pin::Pin;
use std::sync::Arc;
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
    sender: Option<crossbeam_channel::Sender<BoxedTask>>,
    workers: Vec<JoinHandle<()>>,
    work_available: Arc<tokio::sync::Notify>,
}

/// Dropping this handle detaches its task; it does not cancel it.
#[verifier::external_body]
#[verifier::reject_recursive_types(T)]
pub struct PoolHandle<T> {
    rx: crossbeam_channel::Receiver<Result<T, String>>,
}

impl<T> PoolHandle<T> {
    pub uninterp spec fn predicate(&self, value: T) -> bool;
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

pub assume_specification<T>[ PoolHandle::<T>::join ](handle: PoolHandle<T>) -> (result: Result<
    T,
    String,
>)
    ensures
        match result {
            Ok(value) => handle.predicate(value),
            Err(_) => true,
        },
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
type BoxedTask = Box<dyn FnOnce() + Send + 'static>;

#[verifier::external]
impl TrustedPool {
    pub fn new(num_threads: usize) -> Self {
        assert!(
            num_threads > 0,
            "TrustedPool requires at least one worker thread"
        );
        let (sender, receiver) = crossbeam_channel::unbounded::<BoxedTask>();
        let work_available = Arc::new(tokio::sync::Notify::new());
        let mut workers = Vec::with_capacity(num_threads);
        for _ in 0..num_threads {
            let rx = receiver.clone();
            let work_available = work_available.clone();
            workers.push(thread::spawn(move || {
                let runtime = tokio::runtime::Builder::new_current_thread()
                    .build()
                    .expect("failed to create worker runtime");
                let local = tokio::task::LocalSet::new();
                local.spawn_local(async move {
                    loop {
                        let notified = work_available.notified();
                        tokio::pin!(notified);
                        // Register before checking the shared queue to avoid lost wakeups.
                        notified.as_mut().enable();
                        match rx.try_recv() {
                            Ok(factory) => {
                                factory();
                                tokio::task::consume_budget().await;
                            }
                            Err(crossbeam_channel::TryRecvError::Empty) => notified.await,
                            Err(crossbeam_channel::TryRecvError::Disconnected) => break,
                        }
                    }
                });
                // After queue closure, continue polling until all local tasks finish.
                runtime.block_on(local);
            }));
        }
        Self {
            sender: Some(sender),
            workers,
            work_available,
        }
    }

    pub fn submit<F, T>(&self, factory: F) -> PoolHandle<T>
    where
        F: FnOnce() -> LocalFuture<T> + Send + 'static,
        T: Send + 'static,
    {
        let (tx, rx) = crossbeam_channel::bounded(1);
        let boxed: BoxedTask = Box::new(move || {
            tokio::task::spawn_local(async move {
                let result = tokio::task::spawn_local(async move { factory().future.await })
                    .await
                    .map_err(|error| error.to_string());
                let _ = tx.send(result);
            });
        });
        self.sender
            .as_ref()
            .expect("pool not shut down")
            .send(boxed)
            .expect("pool not shut down");
        self.work_available.notify_one();
        PoolHandle { rx }
    }

    pub fn submit_detached<F, T>(&self, factory: F)
    where
        F: FnOnce() -> LocalFuture<T> + Send + 'static,
        T: 'static,
    {
        let boxed: BoxedTask = Box::new(move || {
            tokio::task::spawn_local(async move { factory().future.await });
        });
        self.sender
            .as_ref()
            .expect("pool not shut down")
            .send(boxed)
            .expect("pool not shut down");
        self.work_available.notify_one();
    }

    /// Drain the shared queue and local futures before joining the worker threads.
    /// Failed predecessors can leave successors pending indefinitely.
    pub fn shutdown(mut self) {
        drop(self.sender.take());
        self.work_available.notify_waiters();
        for w in self.workers.drain(..) {
            let _ = w.join();
        }
    }
}

#[verifier::external]
impl Drop for TrustedPool {
    fn drop(&mut self) {
        // Queue closure must wake receivers even when the caller omits shutdown.
        drop(self.sender.take());
        self.work_available.notify_waiters();
    }
}

#[verifier::external]
impl<T> PoolHandle<T> {
    pub fn join(self) -> Result<T, String> {
        self.rx
            .recv()
            .expect("worker dropped sender without sending result")
    }
}
