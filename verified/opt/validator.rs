//! Join, validate, retry, and commit speculative executions in input order.
use super::commit_progress::attempts;
use super::spec::{committed_executions, history_of, traced_task_of};
use super::speculation::{initial, speculate, Attempt, Speculation};
use super::validation::{reads_unwritten, validate_reads};
use super::workers::{merge_exclusive, submit_epoch};
use super::EpochOutput;
use crate::framework::proof::history::lemma_append;
use crate::framework::spec::history::{replay, traced_task_ok};
use crate::framework::spec::runtime::all_ok;
use crate::framework::spec::task::{apply_writes, task_ok, Task};
use crate::framework::store::{Optimistic, OptimisticCommitStore, StoreHandle};
use crate::framework::types::*;
use crate::verified::pool::TrustedPool;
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
        out is Ok ==> out->Ok_0.total_attempts() <= 2 * tasks.len(),
        out is Ok ==> forall|i: int|
            0 <= i < tasks.len() ==> 1 <= #[trigger] out->Ok_0.attempts(i) <= 2,
        out is Ok ==> store.values() == replay(
            old(store).values(),
            out->Ok_0.history(),
            tasks.len() as int,
        ),
        out is Ok ==> out->Ok_0.result_values().len() == tasks.len(),
        out is Ok ==> epoch_local_committed.values() == IMap::<ObjId, S::Value>::empty(),
        all_ok(tasks@) ==> out is Ok,
{
    // Submit all tasks before committing, so workers speculate while the validator commits.
    let jobs = submit_epoch(store, pool, tasks);
    let mut failure = None;

    let tracked committed = Seq::tracked_empty();
    let mut prefix = EpochOutput { results: Vec::new(), committed: Tracked(committed) };
    // The empty prefix replays to the epoch-start values.
    assert(store.layered_values(epoch_local_committed) == store.values());

    // Prefix induction: the `k`-th join commits task `k`, after at most one retry.
    // Join every speculation even after a failure, so no worker still reads storage.
    for job in commit: jobs.into_iter()
        invariant
            failure is None ==> prefix.results.len() == commit.index(),
            jobs.len() == tasks.len(),
            forall|j: int, out: Attempt<T, S::Value, R>|
                0 <= j < jobs.len() && #[trigger] jobs@[j].predicate(out) ==> initial::<S, T, R>(
                    out,
                    tasks@[j],
                    store.values(),
                ),
            // Only a panic records a failure.
            all_ok(tasks@) ==> failure is None,
            prefix.wf(tasks@, store, epoch_local_committed),
    {
        let joined = job.join();
        if failure.is_none() {
            failure = prefix.commit_next(joined, store, epoch_local_committed, Ghost(tasks@)).err();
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
        &&& self.total_attempts() <= 2 * self.results.len()
        &&& store.layered_values(epoch_local_committed) == replay(
            store.values(),
            history_of(committed),
            committed.len() as int,
        )
        &&& committed_executions::<S, T, R>(committed, tasks, self.results@, store.values())
    }

    /// Validate the next task's joined speculation, retry it once if stale, and commit it.
    fn commit_next(
        &mut self,
        joined: Result<Attempt<T, S::Value, R>, String>,
        store: &StoreHandle<S, Optimistic>,
        epoch_local_committed: &mut StoreHandle<S, Optimistic>,
        Ghost(tasks): Ghost<Seq<T>>,
    ) -> (out: Result<(), String>)
        requires
            old(self).results.len() < tasks.len(),
            old(self).wf(tasks, store, old(epoch_local_committed)),
            // The speculation belongs to the next input task, which a retry invokes again.
            joined matches Ok(joined) ==> initial::<S, T, R>(
                joined,
                tasks[old(self).results.len() as int],
                store.values(),
            ),
        ensures
            joined is Ok && task_ok(tasks[old(self).results.len() as int]) ==> out is Ok,
            // A successful step commits one more task.
            out is Ok ==> self.results.len() == old(self).results.len() + 1,
            self.wf(tasks, store, epoch_local_committed),
    {
        // Validate the joined speculation, retrying once if its reads are stale.
        // Failure returns before storage, results, or execution evidence change.
        let i = self.results.len();
        let speculation = match accept_speculation(
            joined,
            store,
            epoch_local_committed,
            Ghost(tasks[i as int]),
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
            let prev = self.committed@;
            self.committed.borrow_mut().tracked_push(execution.get());
            assert(self.committed@.drop_last() == prev);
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
    joined: Result<Attempt<T, S::Value, R>, String>,
    store: &StoreHandle<S, Optimistic>,
    epoch_local_committed: &mut StoreHandle<S, Optimistic>,
    Ghost(task): Ghost<T>,
) -> (out: Result<Speculation<T, S::Value, R>, String>)
    requires
        joined matches Ok(joined) ==> initial::<S, T, R>(joined, task, store.values()),
    ensures
        epoch_local_committed.values() == old(epoch_local_committed).values(),
        joined is Ok && task_ok(task) ==> out is Ok,
        out matches Ok(speculation) ==> {
            let e = speculation.execution@;
            &&& speculation.wf()
            &&& e.invoked::<S>()
            &&& e.task() == task
            &&& match joined {
                Ok((_, Some(first))) => e.attempts() == attempts(
                    reads_unwritten(first.reads@, epoch_local_committed.values()),
                ),
                _ => false,
            }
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
