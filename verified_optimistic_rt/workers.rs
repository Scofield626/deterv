//! Worker submission, validator retries, and storage ownership for optimistic epochs.
//!
//! Initial tasks share the epoch-start store, which no commit changes before the epoch ends.
//! A retry runs on the validator and reads the epoch-local committed store first.
//! `reclaim_store` is the trusted adapter that returns exclusive ownership after workers join.
use super::speculation::{speculate, speculated, ReadView, Speculation};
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
    F: Fn(&mut ReadView<S>) -> (R, Vec<(ObjId, S::Value)>) + Send + 'static,
>(store: &Arc<StoreHandle<S, Optimistic>>, pool: &TrustedPool, tasks: Vec<F>) -> (jobs: Vec<
    PoolHandle<(F, Option<Speculation<F, S::Value, R>>)>,
>) where S::Value: 'static
    requires
        forall|j: int, view: &mut ReadView<S>|
            0 <= j < tasks.len() ==> #[trigger] tasks@[j].requires((view,)),
    ensures
        jobs.len() == tasks.len(),
        forall|j: int, out: (F, Option<Speculation<F, S::Value, R>>)|
            0 <= j < jobs.len() && #[trigger] jobs@[j].predicate(out) ==> speculated::<S, F, R>(
                out,
                tasks@[j],
                j as nat,
                (**store).values(),
            ),
{
    let ghost input = tasks@;
    let mut jobs: Vec<PoolHandle<(F, Option<Speculation<F, S::Value, R>>)>> = Vec::new();
    for task in submit: tasks.into_iter()
        invariant
            jobs.len() == submit.index(),
            submit.seq() == input,
            forall|j: int, view: &mut ReadView<S>|
                0 <= j < input.len() ==> #[trigger] input[j].requires((view,)),
            forall|j: int, out: (F, Option<Speculation<F, S::Value, R>>)|
                0 <= j < jobs.len() && #[trigger] jobs@[j].predicate(out) ==> speculated::<S, F, R>(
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

/// Submit one invocation and retain its task identity in the worker's output contract.
fn submit_speculation<
    S: OptimisticCommitStore + 'static,
    R: Send + 'static,
    F: Fn(&mut ReadView<S>) -> (R, Vec<(ObjId, S::Value)>) + Send + 'static,
>(
    store: &Arc<StoreHandle<S, Optimistic>>,
    pool: &TrustedPool,
    task: F,
    Ghost(task_id): Ghost<nat>,
) -> (job: PoolHandle<(F, Option<Speculation<F, S::Value, R>>)>) where S::Value: 'static
    requires
        forall|view: &mut ReadView<S>| #[trigger] task.requires((view,)),
    ensures
        forall|out: (F, Option<Speculation<F, S::Value, R>>)| #[trigger]
            job.predicate(out) ==> speculated::<S, F, R>(out, task, task_id, (**store).values()),
{
    let shared = store.clone();
    pool.submit(
        move || -> (future: LocalFuture<(F, Option<Speculation<F, S::Value, R>>)>)
            ensures
                forall|out: (F, Option<Speculation<F, S::Value, R>>)| #[trigger]
                    future.predicate(out) ==> speculated::<S, F, R>(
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
    F: Fn(&mut ReadView<S>) -> (R, Vec<(ObjId, S::Value)>),
>(store: Arc<StoreHandle<S, Optimistic>>, task: F, task_id: Ghost<nat>) -> (out: (
    F,
    Option<Speculation<F, S::Value, R>>,
))
    requires
        forall|view: &mut ReadView<S>| #[trigger] task.requires((view,)),
    ensures
        speculated::<S, F, R>(out, task, task_id@, (*store).values()),
{
    speculate(&store, None, task, task_id)
}

/// Rerun a stale transaction on the validator against this epoch's commits.
pub(super) fn retry_speculation<
    S: OptimisticCommitStore,
    R,
    F: Fn(&mut ReadView<S>) -> (R, Vec<(ObjId, S::Value)>),
>(
    store: &StoreHandle<S, Optimistic>,
    epoch_local_committed: &StoreHandle<S, Optimistic>,
    task: F,
    Ghost(task_id): Ghost<nat>,
) -> (out: (F, Option<Speculation<F, S::Value, R>>))
    requires
        forall|view: &mut ReadView<S>| #[trigger] task.requires((view,)),
    ensures
        speculated::<S, F, R>(out, task, task_id, store.layered_values(*epoch_local_committed)),
{
    speculate(store, Some(epoch_local_committed), task, Ghost(task_id))
}

/// Recover exclusive ownership after all worker handles have joined.
/// Each job drops its `Arc` clone before its result exists, and the validator keeps no other clone.
/// Another owner is a runtime bug that Verus does not check, so this panics.
/// The pinned vstd lacks a specification for `Arc::try_unwrap`.
#[verifier::external_body]
pub(super) fn reclaim_store<S>(shared: Arc<S>) -> (store: S)
    ensures
        store == *shared,
{
    Arc::try_unwrap(shared).ok().expect("storage still shared after joining workers")
}

} // verus!
