//! Join, validate, retry, and commit speculative executions in input order.
use super::spec::{committed_executions, history_of, traced_task_of};
use super::speculation::{no_panic, speculate, speculated, Speculation};
use super::validation::validate_reads;
use super::workers::{merge_exclusive, submit_epoch};
use super::EpochOutput;
use crate::framework::proof::history::lemma_append;
use crate::framework::spec::history::{replay, traced_task_ok};
use crate::framework::spec::task::{apply_writes, Task};
use crate::framework::store::{Optimistic, OptimisticCommitStore, StoreHandle};
use crate::framework::types::*;
use crate::verified_rt::pool::{no_pool_job_panics, Joins, PoolHandle, TrustedPool};
use std::sync::Arc;
use vstd::prelude::*;

verus! {

/// Speculate one epoch while validating and committing transactions in input order.
/// Workers share `store` read-only; commits stay in `epoch_local_committed` until every
/// speculation joins, then move into the store.
/// `epoch_local_committed` must start empty and share no state with the store.
/// After an error, it keeps the committed prefix, and `clear` prepares it for reuse.
/// A storage panic can unwind before later speculations join; they finish on `pool`.
/// `EpochOutput::lemma_serial_results` derives sequential results; no bypass access remains an assumption.
pub fn run_epoch<
    S: OptimisticCommitStore + 'static,
    R: Send + 'static,
    T: Task<S::Value, Output = R> + Send + 'static,
>(
    store: &mut Arc<StoreHandle<S, Optimistic>>,
    epoch_local_committed: &mut StoreHandle<S, Optimistic>,
    pool: &TrustedPool,
    tasks: Vec<T>,
) -> (out: Result<EpochOutput<S, R, T>, String>) where S::Value: 'static
    requires
        old(epoch_local_committed).values() == IMap::<ObjId, S::Value>::empty(),
    ensures
        out is Ok ==> out->Ok_0.completed(tasks@, old(store).values()),
        out is Ok ==> store.values() == replay(
            old(store).values(),
            out->Ok_0.history(),
            tasks.len() as int,
        ),
        out is Ok ==> out->Ok_0.result_values().len() == tasks.len(),
        // At most one retry per task, so at most `2 * tasks.len()` task executions.
        out is Ok ==> out->Ok_0.retries() <= tasks.len(),
        out is Ok ==> epoch_local_committed.values() == IMap::<ObjId, S::Value>::empty(),
        no_pool_job_panics() && (forall|j: int|
            0 <= j < tasks.len() ==> no_panic(#[trigger] tasks@[j])) ==> out is Ok,
{
    // Submit all tasks before committing, so workers speculate while the validator commits.
    let jobs = submit_epoch(store, pool, tasks);
    let mut failure = None;

    let tracked mut joins = Joins::new();
    let tracked committed = Seq::tracked_empty();
    let mut prefix = EpochOutput {
        results: Vec::new(),
        committed: Tracked(committed),
        retries: Ghost(0),
    };
    // The empty prefix replays to the epoch-start values.
    assert(store.layered_values(epoch_local_committed) == store.values());

    // Prefix induction: the `k`-th join commits task `k`, after at most one retry.
    // Join every speculation even after a failure, so no worker still reads storage.
    for job in commit: jobs.into_iter()
        invariant
            joins.count() == commit.index(),
            failure is None ==> prefix.results.len() == commit.index() && prefix.retries@
                <= commit.index(),
            jobs.len() == tasks.len(),
            forall|j: int| 0 <= j < jobs.len() ==> (#[trigger] jobs@[j]).index() == j,
            forall|j: int, out: (T, Option<Speculation<T, S::Value, R>>)|
                0 <= j < jobs.len() && #[trigger] jobs@[j].predicate(out) ==> speculated::<S, T, R>(
                    out,
                    tasks@[j],
                    store.values(),
                ),
            // Only a panic records a failure.
            no_pool_job_panics() && (forall|j: int|
                0 <= j < tasks.len() ==> no_panic(#[trigger] tasks@[j])) ==> failure is None,
            prefix.wf(tasks@, store, epoch_local_committed),
    {
        if failure.is_none() {
            failure = prefix.commit_next(
                job,
                Tracked(&mut joins),
                store,
                epoch_local_committed,
                Ghost(tasks@),
            ).err();
        } else {
            let _ = job.join_next(Tracked(&mut joins));
        }
    }
    if let Some(error) = failure {
        return Err(error);
    }
    merge_exclusive(store, epoch_local_committed);
    Ok(prefix)
}

impl<S: OptimisticCommitStore, R, T> EpochOutput<S, R, T> where T: Task<S::Value, Output = R> {
    /// (I1) Abstraction relation: the epoch-local commits over `store` equal the replayed history.
    /// (I2) Prefix property: commit `j` invoked `tasks[j]`, and the commits' history is sequential.
    #[verifier::prophetic]
    spec fn wf(
        &self,
        tasks: Seq<T>,
        store: &StoreHandle<S, Optimistic>,
        epoch_local_committed: &StoreHandle<S, Optimistic>,
    ) -> bool {
        let committed = self.committed@;
        &&& store.layered_values(epoch_local_committed) == replay(
            store.values(),
            history_of(committed),
            committed.len() as int,
        )
        &&& committed_executions::<S, T, R>(committed, tasks, self.results@, store.values())
    }

    /// Join the next task, accept or retry it once, and extend the committed prefix by one.
    fn commit_next(
        &mut self,
        job: PoolHandle<(T, Option<Speculation<T, S::Value, R>>)>,
        Tracked(joins): Tracked<&mut Joins>,
        store: &StoreHandle<S, Optimistic>,
        epoch_local_committed: &mut StoreHandle<S, Optimistic>,
        Ghost(tasks): Ghost<Seq<T>>,
    ) -> (out: Result<(), String>)
        requires
            job.index() == old(joins).count(),
            old(self).results.len() < tasks.len(),
            old(self).wf(tasks, store, old(epoch_local_committed)),
            // The next job belongs to the next input task, which is invoked again on retry.
            forall|joined: (T, Option<Speculation<T, S::Value, R>>)| #[trigger]
                job.predicate(joined) ==> speculated::<S, T, R>(
                    joined,
                    tasks[old(self).results.len() as int],
                    store.values(),
                ),
        ensures
            joins.count() == old(joins).count() + 1,
            no_pool_job_panics() && no_panic(tasks[old(self).results.len() as int]) ==> out is Ok,
            // A successful step commits one more task.
            out is Ok ==> self.results.len() == old(self).results.len() + 1,
            self.retries@ <= old(self).retries@ + 1,
            self.wf(tasks, store, epoch_local_committed),
    {
        // Join and validate the next speculation, retrying once if its reads are stale.
        // Failure returns before storage, results, or execution evidence change.
        let i = self.results.len();
        let speculation = match accept_speculation(
            job.join_next(Tracked(joins)),
            store,
            epoch_local_committed,
            Ghost(tasks[i as int]),
            &mut self.retries,
        ) {
            Ok(speculation) => speculation,
            Err(error) => return Err(error),
        };

        // Apply the accepted execution's writes to the epoch-local committed store.
        let Speculation { writes, result, execution, .. } = speculation;
        commit_writes(Ghost(*store), epoch_local_committed, i as TaskId, writes);

        // One abstract step: append its trace; lemma_append keeps (I1) and (I2).
        proof {
            let history = history_of(self.committed@);
            lemma_append(store.values(), history, traced_task_of(execution@));
            self.committed.borrow_mut().tracked_push(execution.get());
            assert(history_of(self.committed@) =~= history.push(traced_task_of(execution@)));
        }
        self.results.push(result);
        Ok(())
    }
}

/// Keep a joined speculation if no commit this epoch wrote an object it read; otherwise retry it.
/// No commit can race with the retry, so its reads need no second validation.
/// Only a failed join or a task panic returns an error.
fn accept_speculation<S: OptimisticCommitStore, R, T: Task<S::Value, Output = R>>(
    joined: Result<(T, Option<Speculation<T, S::Value, R>>), String>,
    store: &StoreHandle<S, Optimistic>,
    epoch_local_committed: &mut StoreHandle<S, Optimistic>,
    Ghost(task): Ghost<T>,
    retries: &mut Ghost<nat>,
) -> (out: Result<Speculation<T, S::Value, R>, String>)
    requires
        joined matches Ok(joined) ==> speculated::<S, T, R>(joined, task, store.values()),
    ensures
        epoch_local_committed.values() == old(epoch_local_committed).values(),
        retries@ <= old(retries)@ + 1,
        joined is Ok && no_panic(task) ==> out is Ok,
        out matches Ok(speculation) ==> {
            let e = speculation.execution@;
            &&& speculation.wf()
            &&& e.invoked::<S>()
            &&& e.task() == task
            &&& traced_task_ok(store.layered_values(epoch_local_committed), traced_task_of(e))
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
    *retries = Ghost(retries@ + 1);
    match speculate(store, Some(epoch_local_committed), callback) {
        (_, Some(replacement)) => Ok(replacement),
        (_, None) => Err("retry callback panicked".to_string()),
    }
}

/// Apply writes in order to `epoch_local_committed`, so the last write to an object wins.
/// Values read through the epoch-local committed store over `store` then reflect the writes.
fn commit_writes<S: OptimisticCommitStore>(
    Ghost(store): Ghost<StoreHandle<S, Optimistic>>,
    epoch_local_committed: &mut StoreHandle<S, Optimistic>,
    task_id: TaskId,
    writes: Vec<(ObjId, S::Value)>,
)
    ensures
        store.layered_values(epoch_local_committed) == apply_writes(
            store.layered_values(old(epoch_local_committed)),
            writes@,
        ),
{
    broadcast use vstd::seq_lib::group_seq_properties;

    for write in iter: writes.into_iter()
        invariant
            store.layered_values(epoch_local_committed) == apply_writes(
                store.layered_values(old(epoch_local_committed)),
                writes@.take(iter.index() as int),
            ),
    {
        let (object, value) = write;
        epoch_local_committed.write(task_id, object, value);

        proof {
            // Relate the new write to the recursive definition of `apply_writes`.
            let k = iter.index() as int;
            assert(writes@.take(k + 1).drop_last() =~= writes@.take(k));
        }
    }
}

} // verus!
