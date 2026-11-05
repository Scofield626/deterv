//! Join, validate, retry, and commit speculative executions in input order.
use super::commit::commit_writes;
use super::spec::{committed_executions, history_of, trace_of};
use super::speculation::{does_not_panic, speculate, speculated, Execution, ReadView, Speculation};
use super::validation::validate_reads;
use super::workers::submit_epoch;
use super::{finish_epoch, EpochOutput};
use crate::framework::proof::history::lemma_append;
use crate::framework::spec::history::{replay, trace_ok};
use crate::framework::store::{Optimistic, OptimisticCommitStore, StoreHandle};
use crate::framework::types::*;
use crate::verified_rt::pool::{no_pool_job_panics, PoolHandle, TrustedPool};
use std::sync::Arc;
use vstd::prelude::*;

verus! {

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
    let mut failure = None;

    let ghost handles = jobs@;
    let tracked committed = Seq::tracked_empty();
    let mut prefix = CommittedPrefix { results: Vec::new(), committed: Tracked(committed) };
    // The empty prefix replays to the epoch-start values.
    assert(initial.layered_values(*epoch_local_committed) == initial.values());

    // Join, validate, retry if needed, and commit each task in input order.
    // Join every speculation even after a failure, so no worker still reads storage.
    for job in commit: jobs.into_iter()
        invariant
            commit.seq() == handles,
            failure is None ==> prefix.results.len() == commit.index(),
            n == input.len() == handles.len(),
            *shared == initial,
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
            prefix.wf(input, initial, *epoch_local_committed),
    {
        if failure.is_none() {
            failure = prefix.commit_next(job, &shared, epoch_local_committed, Ghost(input)).err();
        } else {
            let _ = job.join();
        }
    }
    if let Some(error) = failure {
        return Err(error);
    }
    Ok(finish_epoch(shared, epoch_local_committed, prefix, Ghost(input)))
}

/// One result and one execution per committed task, in input order.
pub(super) struct CommittedPrefix<S: OptimisticCommitStore, R, F> {
    pub(super) results: Vec<R>,
    pub(super) committed: Tracked<Seq<Execution<F, S::Value, R>>>,
}

impl<S: OptimisticCommitStore, R, F> CommittedPrefix<S, R, F> where
    F: Fn(&mut ReadView<S>) -> (R, Vec<(ObjId, S::Value)>),
 {
    /// (I1) Abstraction relation: the epoch-local commits over `store` equal the replayed history.
    /// (I2) Prefix property: the commits invoked `tasks[0..len]` in order, and their history is sequential.
    #[verifier::prophetic]
    pub(super) open spec fn wf(
        &self,
        tasks: Seq<F>,
        store: StoreHandle<S, Optimistic>,
        epoch_local_committed: StoreHandle<S, Optimistic>,
    ) -> bool {
        let committed = self.committed@;
        &&& store.layered_values(epoch_local_committed) == replay(
            store.values(),
            history_of(committed),
            committed.len() as int,
        )
        &&& committed_executions::<S, F, R>(committed, tasks, self.results@, store.values())
    }

    /// Join the next task, accept or retry it once, and extend the committed prefix by one.
    fn commit_next(
        &mut self,
        job: PoolHandle<(F, Option<Speculation<F, S::Value, R>>)>,
        store: &StoreHandle<S, Optimistic>,
        epoch_local_committed: &mut StoreHandle<S, Optimistic>,
        Ghost(tasks): Ghost<Seq<F>>,
    ) -> (out: Result<(), String>)
        requires
            old(self).results.len() < tasks.len(),
            old(self).wf(tasks, *store, *old(epoch_local_committed)),
            // The next job belongs to the next input task, which can run again on retry.
            forall|joined: (F, Option<Speculation<F, S::Value, R>>)| #[trigger]
                job.predicate(joined) ==> speculated::<S, F, R>(
                    joined,
                    tasks[old(self).results.len() as int],
                    old(self).results.len() as nat,
                    store.values(),
                ),
            forall|view: &mut ReadView<S>| #[trigger]
                tasks[old(self).results.len() as int].requires((view,)),
        ensures
            no_pool_job_panics() && does_not_panic(tasks[old(self).results.len() as int])
                ==> out is Ok,
            // A successful step commits one more task.
            out is Ok ==> self.results.len() == old(self).results.len() + 1,
            self.wf(tasks, *store, *epoch_local_committed),
    {
        // Join and validate the next speculation, retrying once if its reads are stale.
        // Failure returns before storage, results, or execution evidence change.
        let i = self.results.len();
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

        // One abstract step: append its trace; lemma_append keeps (I1) and (I2).
        proof {
            let history = history_of(self.committed@);
            lemma_append(store.values(), history, trace_of(execution@));
            self.committed.borrow_mut().tracked_push(execution.get());
            assert(history_of(self.committed@) =~= history.push(trace_of(execution@)));
        }
        self.results.push(result);
        Ok(())
    }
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
            &&& trace_ok(store.layered_values(*epoch_local_committed), trace_of(e))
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
