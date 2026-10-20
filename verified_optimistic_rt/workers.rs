//! Worker submission, joining, and storage ownership for optimistic epochs.
//!
//! Initial tasks share unchanged storage and all finish before the coordinator can commit.
//! A retry uses the same submission path, with no concurrent commits.
//! `reclaim_store` is the trusted adapter that returns exclusive ownership after workers join.
use super::speculation::{speculate, ReadView, Speculation};
use crate::framework::store::{StoreHandle, Versioned, VersionedCommitStore};
use crate::framework::types::ObjId;
use crate::verified_rt::pool::{LocalFuture, PoolHandle, TrustedPool};
use std::sync::Arc;
use vstd::prelude::*;

verus! {

broadcast use {vstd::seq::group_seq_lemmas, vstd::seq_lib::group_seq_properties};

/// Join every initial speculation before committing, even when a worker fails.
/// Joining in input order overlaps the joins with the remaining speculation.
pub(super) fn speculate_epoch<
    S: VersionedCommitStore + 'static,
    R: Send + 'static,
    F: Fn(&ReadView<S>) -> (R, Vec<(ObjId, S::Value)>) + Send + 'static,
>(store: &Arc<StoreHandle<S, Versioned>>, pool: &TrustedPool, tasks: Vec<F>) -> (out: Result<
    Vec<(F, Speculation<F, S::Value, R>)>,
    String,
>) where S::Value: 'static
    requires
        forall|j: int, view: &ReadView<S>|
            0 <= j < tasks.len() ==> #[trigger] tasks@[j].requires((view,)),
    ensures
        out is Ok ==> out->Ok_0.len() == tasks.len(),
        out is Ok ==> forall|j: int|
            #![trigger out->Ok_0@[j]]
            0 <= j < out->Ok_0.len() ==> {
                &&& out->Ok_0@[j].0 == tasks@[j]
                &&& out->Ok_0@[j].1.from::<S>(tasks@[j], j as nat, **store)
            },
{
    let ghost input = tasks@;

    // Submit all tasks before waiting, so workers can speculate concurrently.
    let n = tasks.len();
    let mut jobs: Vec<PoolHandle<(F, Speculation<F, S::Value, R>)>> = Vec::new();
    for task in submit: tasks.into_iter()
        invariant
            jobs.len() == submit.index(),
            submit.seq() == input,
            n == input.len(),
            forall|j: int, view: &ReadView<S>|
                0 <= j < input.len() ==> #[trigger] input[j].requires((view,)),
            forall|j: int, out: (F, Speculation<F, S::Value, R>)|
                0 <= j < jobs.len() && #[trigger] jobs@[j].predicate(out) ==> out.0 == input[j]
                    && out.1.from::<S>(input[j], j as nat, **store),
    {
        jobs.push(submit_speculation(store, pool, task, Ghost(jobs.len() as nat)));
    }

    // Join in input order and keep draining after a failure.
    // Every worker must release storage before the coordinator can reclaim it.
    let mut speculations: Vec<(F, Speculation<F, S::Value, R>)> = Vec::new();
    let mut failure = None;
    let ghost handles = jobs@;
    for job in join: jobs.into_iter()
        invariant
            join.seq() == handles,
            n == input.len() == handles.len(),
            forall|j: int, out: (F, Speculation<F, S::Value, R>)|
                0 <= j < handles.len() && #[trigger] handles[j].predicate(out) ==> out.0 == input[j]
                    && out.1.from::<S>(input[j], j as nat, **store),
            failure is None ==> speculations.len() == join.index(),
            failure is None ==> forall|j: int|
                #![trigger speculations@[j]]
                0 <= j < speculations.len() ==> {
                    &&& speculations@[j].0 == input[j]
                    &&& speculations@[j].1.from::<S>(input[j], j as nat, **store)
                },
    {
        match job.join() {
            Ok(output) => speculations.push(output),
            Err(error) => failure = Some(error),
        }
    }

    if let Some(error) = failure {
        return Err(error);
    }
    Ok(speculations)
}

/// Submit one invocation and retain its task identity in the worker's output contract.
/// Initial speculation and retries use this same path.
pub(super) fn submit_speculation<
    S: VersionedCommitStore + 'static,
    R: Send + 'static,
    F: Fn(&ReadView<S>) -> (R, Vec<(ObjId, S::Value)>) + Send + 'static,
>(
    store: &Arc<StoreHandle<S, Versioned>>,
    pool: &TrustedPool,
    task: F,
    Ghost(task_id): Ghost<nat>,
) -> (job: PoolHandle<(F, Speculation<F, S::Value, R>)>) where S::Value: 'static
    requires
        forall|view: &ReadView<S>| #[trigger] task.requires((view,)),
    ensures
        forall|out: (F, Speculation<F, S::Value, R>)| #[trigger]
            job.predicate(out) ==> out.0 == task && out.1.from::<S>(task, task_id, **store),
{
    let shared = store.clone();
    pool.submit(
        move || -> (future: LocalFuture<(F, Speculation<F, S::Value, R>)>)
            ensures
                forall|out: (F, Speculation<F, S::Value, R>)| #[trigger]
                    future.predicate(out) ==> out.0 == task && out.1.from::<S>(
                        task,
                        task_id,
                        **store,
                    ),
            { LocalFuture::new(speculate(shared, task, Ghost(task_id))) },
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
