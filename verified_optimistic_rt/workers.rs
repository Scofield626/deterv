//! Worker submission and storage ownership for optimistic epochs.
//!
//! Initial tasks share the epoch-start store, which no commit changes before the epoch ends.
//! `merge_exclusive` is the trusted adapter that writes the store once every worker has joined.
use super::speculation::{speculate, speculated, Speculation};
use crate::framework::spec::task::Task;
use crate::framework::store::{Optimistic, OptimisticCommitStore, StoreHandle};
use crate::framework::types::ObjId;
use crate::verified_rt::pool::{LocalFuture, PoolHandle, TrustedPool};
use std::sync::Arc;
use vstd::prelude::*;

verus! {

/// Submit every initial speculation against the epoch-start store.
pub(super) fn submit_epoch<
    S: OptimisticCommitStore + 'static,
    R: Send + 'static,
    T: Task<S::Value, Output = R> + Send + 'static,
>(store: &Arc<StoreHandle<S, Optimistic>>, pool: &TrustedPool, tasks: Vec<T>) -> (jobs: Vec<
    PoolHandle<(T, Option<Speculation<T, S::Value, R>>)>,
>) where S::Value: 'static
    ensures
        jobs.len() == tasks.len(),
        forall|j: int, out: (T, Option<Speculation<T, S::Value, R>>)|
            0 <= j < jobs.len() && #[trigger] jobs@[j].predicate(out) ==> speculated::<S, T, R>(
                out,
                tasks@[j],
                j as nat,
                (**store).values(),
            ),
{
    let ghost input = tasks@;
    let mut jobs: Vec<PoolHandle<(T, Option<Speculation<T, S::Value, R>>)>> = Vec::new();
    for task in submit: tasks.into_iter()
        invariant
            jobs.len() == submit.index(),
            submit.seq() == input,
            forall|j: int, out: (T, Option<Speculation<T, S::Value, R>>)|
                0 <= j < jobs.len() && #[trigger] jobs@[j].predicate(out) ==> speculated::<S, T, R>(
                    out,
                    input[j],
                    j as nat,
                    (**store).values(),
                ),
    {
        jobs.push(submit_speculation(store, pool, task, Ghost(jobs.len() as nat)));
    }
    jobs
}

/// Submit one execution and retain its task identity in the worker's output contract.
fn submit_speculation<
    S: OptimisticCommitStore + 'static,
    R: Send + 'static,
    T: Task<S::Value, Output = R> + Send + 'static,
>(
    store: &Arc<StoreHandle<S, Optimistic>>,
    pool: &TrustedPool,
    task: T,
    Ghost(task_id): Ghost<nat>,
) -> (job: PoolHandle<(T, Option<Speculation<T, S::Value, R>>)>) where S::Value: 'static
    ensures
        forall|out: (T, Option<Speculation<T, S::Value, R>>)| #[trigger]
            job.predicate(out) ==> speculated::<S, T, R>(out, task, task_id, (**store).values()),
{
    let shared = store.clone();
    pool.submit(
        move || -> (future: LocalFuture<(T, Option<Speculation<T, S::Value, R>>)>)
            ensures
                forall|out: (T, Option<Speculation<T, S::Value, R>>)| #[trigger]
                    future.predicate(out) ==> speculated::<S, T, R>(
                        out,
                        task,
                        task_id,
                        (**store).values(),
                    ),
            { LocalFuture::new(speculate_shared(shared, task, Ghost(task_id))) },
    )
}

/// Adapt `speculate` for pool jobs, which need an owned future over the epoch-start store.
/// The pinned Verus rejects async blocks, so this async fn owns the `Arc` instead.
async fn speculate_shared<
    S: OptimisticCommitStore,
    R,
    T: Task<S::Value, Output = R>,
>(store: Arc<StoreHandle<S, Optimistic>>, task: T, task_id: Ghost<nat>) -> (out: (
    T,
    Option<Speculation<T, S::Value, R>>,
))
    ensures
        speculated::<S, T, R>(out, task, task_id@, (*store).values()),
{
    speculate(&store, None, task, task_id)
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
        (**store).values() == (**old(store)).layered_values(*old(epoch_local_committed)),
        epoch_local_committed.values() == IMap::<ObjId, S::Value>::empty(),
{
    Arc::get_mut(store).expect("storage still shared after joining workers").merge(
        epoch_local_committed,
    )
}

} // verus!
