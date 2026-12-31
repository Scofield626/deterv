//! Worker submission and storage ownership for optimistic epochs.
//!
//! Initial tasks share the epoch-start store, which no commit changes before the epoch ends.
//! `merge_exclusive` is the trusted adapter that writes the store once every worker has joined.
use super::speculation::{initial, speculate, Attempt, Job};
use crate::framework::spec::task::Task;
use crate::framework::store::{Optimistic, OptimisticCommitStore, StoreHandle};
use crate::framework::types::ObjId;
use crate::verified::pool::{LocalFuture, PoolHandle, TrustedPool};
use std::sync::Arc;
use vstd::prelude::*;

verus! {

/// Submit every initial speculation against the epoch-start store.
pub(super) fn submit_epoch<
    S: OptimisticCommitStore + 'static,
    R: Send + 'static,
    T: Task<S::Value, Output = R> + Send + 'static,
>(store: &Arc<StoreHandle<S, Optimistic>>, pool: &TrustedPool, tasks: Vec<T>) -> (jobs: Vec<
    PoolHandle<Attempt<T, S::Value, R>>,
>) where S::Value: 'static
    ensures
        jobs.len() == tasks.len(),
        forall|j: int, out: Attempt<T, S::Value, R>|
            0 <= j < jobs.len() && #[trigger] jobs@[j].predicate(out) ==> initial::<S, T, R>(
                out,
                tasks@[j],
                store.values(),
            ),
{
    let mut jobs: Vec<PoolHandle<Attempt<T, S::Value, R>>> = Vec::new();
    for task in submit: tasks.into_iter()
        invariant
            jobs.len() == submit.index(),
            forall|j: int, out: Attempt<T, S::Value, R>|
                0 <= j < jobs.len() && #[trigger] jobs@[j].predicate(out) ==> initial::<S, T, R>(
                    out,
                    tasks@[j],
                    store.values(),
                ),
    {
        let shared = store.clone();
        let job = pool.submit(
            move || -> (future: LocalFuture<Attempt<T, S::Value, R>>)
                ensures
                    forall|out: Attempt<T, S::Value, R>| #[trigger]
                        future.predicate(out) ==> initial::<S, T, R>(out, task, store.values()),
                { LocalFuture::new(speculate_shared(shared, task)) },
        );
        jobs.push(job);
    }
    jobs
}

/// Adapt `speculate` for pool jobs, which need an owned future over the epoch-start store.
/// The pinned Verus rejects async blocks, so this async fn owns the `Arc` instead.
async fn speculate_shared<S: OptimisticCommitStore, R, T: Task<S::Value, Output = R>>(
    store: Arc<StoreHandle<S, Optimistic>>,
    task: T,
) -> (out: Attempt<T, S::Value, R>)
    ensures
        initial::<S, T, R>(out, task, store.values()),
{
    speculate(&store, None, Job::new(task))
}

/// Move `epoch_local_committed` into the store after all worker handles have joined.
/// Each job drops its `Arc` clone before its join returns, and the validator keeps no other clone.
/// Another owner is a runtime bug that Verus does not check, so this panics.
/// The postcondition describes a normal return; it does not prove the last-owner condition or exclude this panic.
/// The pinned vstd lacks a specification for `Arc::get_mut`.
#[verifier::external_body]
pub(super) fn merge_exclusive<S: OptimisticCommitStore>(
    store: &mut Arc<StoreHandle<S, Optimistic>>,
    epoch_local_committed: &mut StoreHandle<S, Optimistic>,
)
    ensures
        store.values() == old(store).layered_values(old(epoch_local_committed)),
        epoch_local_committed.values() == IMap::<ObjId, S::Value>::empty(),
{
    Arc::get_mut(store).expect("storage still shared after joining workers").merge(
        epoch_local_committed,
    )
}

} // verus!
