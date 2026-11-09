//! Worker threads with Tokio local executors and explicit completion contracts.
//!
//! Verus currently crashes when a verified future must satisfy `Send` (#2323).
//! Workers therefore receive `Send` factories and create futures on their own
//! thread. Each local executor suspends dependency waits without parking its worker.
//!
//! The unverified pessimistic runtime uses `tokio::spawn`, which requires `Send`
//! futures. It has no Verus restriction and uses Tokio's scheduler directly.
//! Performance comparisons therefore include scheduling differences between the
//! verified and unverified pessimistic runtimes.
#![cfg_attr(verus_keep_ghost, verus::trusted)]
use std::future::Future;
use std::marker::PhantomData;
use std::pin::Pin;

use vstd::future::*;
use vstd::prelude::*;

pub use crate::framework::spec::runtime::no_pool_job_panics;

#[verifier::external]
#[path = "../shared/worker_pool.rs"]
mod worker_pool;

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
    inner: worker_pool::WorkerPool,
}

/// Dropping this handle detaches its task; it does not cancel it.
#[verifier::external_body]
#[verifier::reject_recursive_types(T)]
pub struct PoolHandle<T> {
    rx: crossbeam_channel::Receiver<Result<T, String>>,
}

impl<T> PoolHandle<T> {
    pub uninterp spec fn predicate(&self, value: T) -> bool;

    /// The number of joins its caller makes before joining this handle.
    pub uninterp spec fn index(&self) -> nat;

    /// Join this handle as its caller's next join, which `joins` counts.
    #[verifier::external_body]
    #[verifier::deprecated_postcondition_mut_ref_style(false)]
    pub fn join_next(self, Tracked(joins): Tracked<&mut Joins>) -> (result: Result<T, String>)
        requires
            self.index() == old(joins).count(),
        ensures
            final(joins).count() == old(joins).count() + 1,
            result matches Ok(value) ==> self.predicate(value),
            no_pool_job_panics() ==> result is Ok,
    {
        self.join()
    }
}

/// How many pool handles its holder has joined.
pub tracked struct Joins {
    ghost count: nat,
}

impl Joins {
    pub closed spec fn count(self) -> nat {
        self.count
    }

    pub proof fn new() -> (tracked joins: Self)
        ensures
            joins.count() == 0,
    {
        Joins { count: 0 }
    }
}

impl TrustedPool {
    /// Submit the job that its caller joins after `index` other joins.
    #[verifier::external_body]
    pub fn submit_job<F, T>(&self, factory: F, Ghost(index): Ghost<nat>) -> (handle: PoolHandle<
        T,
    >) where F: FnOnce() -> LocalFuture<T> + Send + 'static, T: Send + 'static
        requires
            factory.requires(()),
        ensures
            handle.index() == index,
            forall|value: T| #[trigger]
                handle.predicate(value) ==> exists|future: LocalFuture<T>|
                    factory.ensures((), future) && #[trigger] future.predicate(value),
    {
        self.submit(factory)
    }
}

/// Evidence that the pool accepted one detached factory; it carries no result.
#[verifier::external_body]
#[verifier::reject_recursive_types(T)]
pub struct Submitted<T> {
    _marker: PhantomData<T>,
}

impl<T> Submitted<T> {
    pub uninterp spec fn predicate(&self, value: T) -> bool;
}

pub assume_specification<F, T>[ TrustedPool::submit_detached ](
    pool: &TrustedPool,
    factory: F,
) -> (submitted: Submitted<T>) where F: FnOnce() -> LocalFuture<T> + Send + 'static, T: 'static
    requires
        factory.requires(()),
    ensures
        forall|value: T| #[trigger]
            submitted.predicate(value) ==> exists|future: LocalFuture<T>|
                factory.ensures((), future) && #[trigger] future.predicate(value),
;

} // verus!
#[verifier::external]
impl TrustedPool {
    pub fn new(num_threads: usize) -> Self {
        Self {
            inner: worker_pool::WorkerPool::new(num_threads, None),
        }
    }

    pub fn submit<F, T>(&self, factory: F) -> PoolHandle<T>
    where
        F: FnOnce() -> LocalFuture<T> + Send + 'static,
        T: Send + 'static,
    {
        let (tx, rx) = crossbeam_channel::bounded(1);
        self.inner.execute(move || {
            tokio::task::spawn_local(async move {
                let result = tokio::task::spawn_local(async move { factory().future.await })
                    .await
                    .map_err(|error| error.to_string());
                let _ = tx.send(result);
            });
        });
        PoolHandle { rx }
    }

    pub fn submit_detached<F, T>(&self, factory: F) -> Submitted<T>
    where
        F: FnOnce() -> LocalFuture<T> + Send + 'static,
        T: 'static,
    {
        self.inner.execute(move || {
            tokio::task::spawn_local(async move { factory().future.await });
        });
        Submitted {
            _marker: PhantomData,
        }
    }

    /// Drain the shared queue and local futures before joining the worker threads.
    /// Failed predecessors can leave successors pending indefinitely.
    pub fn shutdown(mut self) {
        self.inner.shutdown();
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
