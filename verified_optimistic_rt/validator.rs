//! Join, validate, retry, and commit speculative executions in input order.
use super::commit::commit_writes;
use super::spec::{apply_committed, committed_executions, committed_outputs};
use super::speculation::{
    does_not_panic, read_set, speculate, speculated, Execution, ReadView, Speculation,
};
use super::validation::validate_reads;
use super::workers::submit_epoch;
use super::{finish_epoch, EpochOutput};
use crate::framework::spec::task::values_agree_on;
use crate::framework::store::{Optimistic, OptimisticCommitStore, StoreHandle};
use crate::framework::types::*;
use crate::verified_rt::pool::{no_pool_job_panics, PoolHandle, TrustedPool};
use std::sync::Arc;
use vstd::prelude::*;

verus! {

broadcast use {vstd::seq::group_seq_lemmas, vstd::seq_lib::group_seq_properties};

/// Speculate one epoch while validating and committing transactions in input order.
/// Commits stay in `epoch_local_committed` until every speculation joins, then move into the store.
/// `epoch_local_committed` must start empty and share no state with the store.
/// After an error, it keeps the committed prefix, and `clear` prepares it for reuse.
/// A storage panic can unwind before later speculations join; they finish on `pool`.
/// `EpochOutput::lemma_serial_results` derives sequential results; no bypass access remains an assumption.
pub fn run_epoch<
    S: OptimisticCommitStore + 'static,
    R: Send + 'static,
    F: Fn(&mut ReadView<S>) -> (R, Vec<(ObjId, S::Value)>) + Send + 'static,
>(
    store: StoreHandle<S, Optimistic>,
    epoch_local_committed: &mut StoreHandle<S, Optimistic>,
    pool: &TrustedPool,
    tasks: Vec<F>,
) -> (out: Result<EpochOutput<S, R, F>, String>) where S::Value: 'static
    requires
        old(epoch_local_committed).values() == IMap::<ObjId, S::Value>::empty(),
        forall|j: int, view: &mut ReadView<S>|
            0 <= j < tasks.len() ==> #[trigger] tasks@[j].requires((view,)),
    ensures
        out is Ok ==> out->Ok_0.completed(tasks@, store.values()),
        out is Ok ==> out->Ok_0.result_values().len() == tasks.len(),
        out is Ok ==> epoch_local_committed.values() == IMap::<ObjId, S::Value>::empty(),
        no_pool_job_panics() && (forall|j: int|
            0 <= j < tasks.len() ==> does_not_panic(#[trigger] tasks@[j])) ==> out is Ok,
{
    let ghost initial = store;
    let ghost input = tasks@;

    // Submit all tasks before committing, so workers speculate while the validator commits.
    let n = tasks.len();
    let shared = Arc::new(store);
    let jobs = submit_epoch(&shared, pool, tasks);
    let mut results = Vec::new();
    let mut i: usize = 0;
    let mut failure = None;

    let ghost handles = jobs@;
    // One record per task: the attempt that committed; attempts that failed validation are dropped.
    let tracked mut committed: Seq<Execution<F, S::Value, R>> = Seq::tracked_empty();

    // Join, validate, retry if needed, and commit each task in input order.
    // Join every speculation even after a failure, so no worker still reads storage.
    for job in commit: jobs.into_iter()
        invariant
            commit.seq() == handles,
            i <= commit.index(),
            failure is None ==> i == commit.index(),
            n == input.len() == handles.len(),
            *shared == initial,
            results.len() == i,
            forall|j: int, view: &mut ReadView<S>|
                0 <= j < input.len() ==> #[trigger] input[j].requires((view,)),
            forall|j: int, out: (F, Option<Speculation<F, S::Value, R>>)|
                0 <= j < n && #[trigger] handles[j].predicate(out) ==> speculated::<S, F, R>(
                    out,
                    input[j],
                    j as nat,
                    initial.values(),
                ),
            // Only a panic records a failure.
            no_pool_job_panics() && (forall|j: int|
                0 <= j < n ==> does_not_panic(#[trigger] input[j])) ==> failure is None,
            initial.layered_values(*epoch_local_committed) == apply_committed(
                initial.values(),
                committed,
            ),
            committed_executions::<S, F, R>(committed, input, results@, initial.values()),
    {
        if failure.is_none() {
            match commit_next(
                job,
                &shared,
                epoch_local_committed,
                &mut results,
                Tracked(&mut committed),
                Ghost(input),
            ) {
                Ok(()) => i += 1,
                Err(error) => failure = Some(error),
            }
        } else {
            let _ = job.join();
        }
    }
    if let Some(error) = failure {
        return Err(error);
    }
    Ok(finish_epoch(shared, epoch_local_committed, results, Tracked(committed), Ghost(input)))
}

/// Join the next task, accept or retry it once, and extend the committed prefix by one.
/// Under the no-panic hypotheses, returning preserves earlier commits and advances the prefix.
fn commit_next<S: OptimisticCommitStore, R, F: Fn(&mut ReadView<S>) -> (R, Vec<(ObjId, S::Value)>)>(
    job: PoolHandle<(F, Option<Speculation<F, S::Value, R>>)>,
    store: &StoreHandle<S, Optimistic>,
    epoch_local_committed: &mut StoreHandle<S, Optimistic>,
    results: &mut Vec<R>,
    Tracked(committed): Tracked<&mut Seq<Execution<F, S::Value, R>>>,
    Ghost(tasks): Ghost<Seq<F>>,
) -> (out: Result<(), String>)
    requires
        old(results).len() < tasks.len(),
        // Results, execution evidence, and storage describe the same committed prefix.
        committed_executions::<S, F, R>(*old(committed), tasks, old(results)@, store.values()),
        store.layered_values(*old(epoch_local_committed)) == apply_committed(
            store.values(),
            *old(committed),
        ),
        // The next job belongs to the next input task, which can run again on retry.
        forall|joined: (F, Option<Speculation<F, S::Value, R>>)| #[trigger]
            job.predicate(joined) ==> speculated::<S, F, R>(
                joined,
                tasks[old(results).len() as int],
                old(results).len() as nat,
                store.values(),
            ),
        forall|view: &mut ReadView<S>| #[trigger]
            tasks[old(results).len() as int].requires((view,)),
    ensures
        no_pool_job_panics() && does_not_panic(tasks[old(results).len() as int]) ==> out is Ok,
        // A successful step adds one result; failure preserves the prefix length.
        results.len() == old(results).len() + if out is Ok {
            1int
        } else {
            0int
        },
        // Earlier results and executions stay unchanged, and the extended prefix remains valid.
        results@.take(old(results).len() as int) == old(results)@,
        committed.take(old(committed).len() as int) == *old(committed),
        committed_executions::<S, F, R>(*committed, tasks, results@, store.values()),
        store.layered_values(*epoch_local_committed) == apply_committed(store.values(), *committed),
        out is Err ==> epoch_local_committed.values() == old(epoch_local_committed).values(),
{
    // Join and validate the next speculation, retrying once if its reads are stale.
    // Failure returns before storage, results, or execution evidence change.
    let i = results.len();
    let speculation = match accept_speculation(
        job.join(),
        store,
        epoch_local_committed,
        Ghost(tasks[i as int]),
        Ghost(i as nat),
    ) {
        Ok(speculation) => speculation,
        Err(error) => return Err(error),
    };

    // Apply the accepted invocation's writes to the epoch-local committed store.
    let Speculation { writes, result, execution, .. } = speculation;
    commit_writes(Ghost(*store), epoch_local_committed, i as TaskId, writes);

    // Extend execution evidence and results together, preserving every earlier prefix.
    proof {
        let ghost previous_committed = *committed;
        committed.tracked_push(execution.get());
        assert(committed_outputs(*committed).drop_last() =~= committed_outputs(previous_committed));
        assert forall|j: int| 0 <= j <= i implies #[trigger] committed.take(j)
            == previous_committed.take(j) by {}
    }
    results.push(result);
    Ok(())
}

/// Keep a joined speculation if no commit this epoch wrote an object it read; otherwise retry it.
/// No commit can race with the retry, so its reads need no second validation.
/// Only a failed join or a callback panic returns an error.
fn accept_speculation<
    S: OptimisticCommitStore,
    R,
    F: Fn(&mut ReadView<S>) -> (R, Vec<(ObjId, S::Value)>),
>(
    joined: Result<(F, Option<Speculation<F, S::Value, R>>), String>,
    store: &StoreHandle<S, Optimistic>,
    epoch_local_committed: &mut StoreHandle<S, Optimistic>,
    Ghost(task): Ghost<F>,
    Ghost(task_id): Ghost<nat>,
) -> (out: Result<Speculation<F, S::Value, R>, String>)
    requires
        joined matches Ok(joined) ==> speculated::<S, F, R>(joined, task, task_id, store.values()),
        forall|view: &mut ReadView<S>| #[trigger] task.requires((view,)),
    ensures
        epoch_local_committed.values() == old(epoch_local_committed).values(),
        joined is Ok && does_not_panic(task) ==> out is Ok,
        out matches Ok(speculation) ==> {
            let e = speculation.execution@;
            &&& speculation.wf()
            &&& e.invoked::<S>()
            &&& e.task() == task
            &&& e.task_id() == task_id
            &&& values_agree_on(
                e.input_state(),
                store.layered_values(*epoch_local_committed),
                read_set(e.reads()),
            )
        },
{
    let (callback, speculation) = match joined {
        Ok((callback, Some(speculation))) => (callback, speculation),
        Ok((_, None)) => return Err("speculation callback panicked".to_string()),
        Err(error) => return Err(error),
    };
    if validate_reads(epoch_local_committed, &speculation.reads) {
        return Ok(speculation);
    }
    match speculate(store, Some(&*epoch_local_committed), callback, Ghost(task_id)) {
        (_, Some(replacement)) => Ok(replacement),
        (_, None) => Err("retry callback panicked".to_string()),
    }
}

} // verus!
