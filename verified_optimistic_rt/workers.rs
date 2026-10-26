//! Worker submission, validator retries, and storage ownership for optimistic epochs.
//!
//! Initial tasks share the epoch-start store, which no commit changes before the epoch ends.
//! A retry runs on the validator and reads the epoch-local committed store first.
//! `reclaim_store` is the trusted adapter that returns exclusive ownership after workers join.
use super::speculation::{layered, speculate, ReadView, Speculation};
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
    PoolHandle<(F, Speculation<F, S::Value, R>)>,
>) where S::Value: 'static
    requires
        forall|j: int, view: &mut ReadView<S>|
            0 <= j < tasks.len() ==> #[trigger] tasks@[j].requires((view,)),
    ensures
        jobs.len() == tasks.len(),
        forall|j: int, out: (F, Speculation<F, S::Value, R>)|
            0 <= j < jobs.len() && #[trigger] jobs@[j].predicate(out) ==> out.0 == tasks@[j]
                && out.1.from::<S>(tasks@[j], j as nat, (**store).values(), (**store).versions()),
{
    let ghost input = tasks@;
    let mut jobs: Vec<PoolHandle<(F, Speculation<F, S::Value, R>)>> = Vec::new();
    for task in submit: tasks.into_iter()
        invariant
            jobs.len() == submit.index(),
            submit.seq() == input,
            forall|j: int, view: &mut ReadView<S>|
                0 <= j < input.len() ==> #[trigger] input[j].requires((view,)),
            forall|j: int, out: (F, Speculation<F, S::Value, R>)|
                0 <= j < jobs.len() && #[trigger] jobs@[j].predicate(out) ==> out.0 == input[j]
                    && out.1.from::<S>(
                    input[j],
                    j as nat,
                    (**store).values(),
                    (**store).versions(),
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
) -> (job: PoolHandle<(F, Speculation<F, S::Value, R>)>) where S::Value: 'static
    requires
        forall|view: &mut ReadView<S>| #[trigger] task.requires((view,)),
    ensures
        forall|out: (F, Speculation<F, S::Value, R>)| #[trigger]
            job.predicate(out) ==> out.0 == task && out.1.from::<S>(
                task,
                task_id,
                (**store).values(),
                (**store).versions(),
            ),
{
    let shared = store.clone();
    pool.submit(
        move || -> (future: LocalFuture<(F, Speculation<F, S::Value, R>)>)
            ensures
                forall|out: (F, Speculation<F, S::Value, R>)| #[trigger]
                    future.predicate(out) ==> out.0 == task && out.1.from::<S>(
                        task,
                        task_id,
                        (**store).values(),
                        (**store).versions(),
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
    Speculation<F, S::Value, R>,
))
    requires
        forall|view: &mut ReadView<S>| #[trigger] task.requires((view,)),
    ensures
        out.0 == task,
        out.1.from::<S>(task, task_id@, (*store).values(), (*store).versions()),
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
) -> (out: Result<(F, Speculation<F, S::Value, R>), String>)
    requires
        forall|view: &mut ReadView<S>| #[trigger] task.requires((view,)),
        layered(*store, *epoch_local_committed),
    ensures
        out is Ok ==> out->Ok_0.1.from::<S>(
            task,
            task_id,
            store.layered_values(*epoch_local_committed),
            epoch_local_committed.versions(),
        ),
{
    catch_panic(
        move || -> (out: (F, Speculation<F, S::Value, R>))
            requires
                forall|view: &mut ReadView<S>| #[trigger] task.requires((view,)),
                layered(*store, *epoch_local_committed),
            ensures
                out.1.from::<S>(
                    task,
                    task_id,
                    store.layered_values(*epoch_local_committed),
                    epoch_local_committed.versions(),
                ),
            { speculate(store, Some(epoch_local_committed), task, Ghost(task_id)) },
    )
}

/// A panicking retry becomes an error, as a panicking pool job does.
#[verifier::external_body]
fn catch_panic<T, F: FnOnce() -> T>(f: F) -> (out: Result<T, String>)
    requires
        f.requires(()),
    ensures
        out is Ok ==> f.ensures((), out->Ok_0),
{
    std::panic::catch_unwind(std::panic::AssertUnwindSafe(f)).map_err(
        |panic|
            format!(
                "retry callback panicked: {}",
                panic.downcast_ref::<&str>().copied().or_else(
                    || panic.downcast_ref::<String>().map(String::as_str),
                ).unwrap_or("non-string payload"),
            ),
    )
}

/// Recover exclusive ownership after all worker handles have joined.
/// The pinned vstd lacks a specification for `Arc::try_unwrap`.
#[verifier::external_body]
pub(super) fn reclaim_store<S>(shared: Arc<S>) -> (out: Result<S, String>)
    ensures
        out is Ok ==> out->Ok_0 == *shared,
{
    Arc::try_unwrap(shared).map_err(|_| "storage still shared after joining workers".to_string())
}

} // verus!
