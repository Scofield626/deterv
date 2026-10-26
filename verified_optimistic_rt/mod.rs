//! Speculate concurrently while validating and committing transactions in input order.
//!
//! All initial invocations read the epoch-start store.
//! Commits stay in an epoch-local committed store until the epoch ends.
//! The validator retries stale invocations against the committed prefix, then applies their writes.
//! Successful output connects each result to its invocation and storage to the ordered commits.
#![verifier::deprecated_postcondition_mut_ref_style(true)]
use crate::framework::spec::sequential::{
    lemma_sequential_execution_executed_tasks, log_task_ids, sequential_execution, ExecutionState,
    Transaction,
};
use crate::framework::spec::task::{values_after, values_agree_on, TaskOutput};
use crate::framework::store::{write_data_objs, Optimistic, OptimisticCommitStore, StoreHandle};
use crate::framework::types::*;
use crate::verified_rt::pool::TrustedPool;
mod commit;
mod refinement;
mod speculation;
mod store;
mod validation;
mod workers;
use commit::{commit_writes, versions_bounded};
pub use speculation::{deterministic_optimistic_task, ReadView};
use speculation::{layered, Execution, Speculation};
use std::collections::HashSet;
use std::sync::Arc;
pub use store::InMemoryOptimisticStore;
use validation::{reads_match, validate_reads};
use vstd::prelude::*;
use workers::{reclaim_store, retry_speculation, submit_epoch};

verus! {

broadcast use {vstd::seq::group_seq_lemmas, vstd::seq_lib::group_seq_properties};

/// Each execution's result and ordered writes.
spec fn committed_outputs<F, V, R>(committed: Seq<Execution<F, V, R>>) -> Seq<TaskOutput<V, R>> {
    committed.map_values(
        |e: Execution<F, V, R>| TaskOutput { result: e.result(), writes: e.writes() },
    )
}

/// Values after applying each execution's writes in input order.
spec fn apply_committed<F, V, R>(
    values: IMap<ObjId, V>,
    committed: Seq<Execution<F, V, R>>,
) -> IMap<ObjId, V> {
    values_after(values, committed_outputs(committed))
}

/// Each committed execution read the versions and values left by the preceding log prefix.
/// Its `values_agree_on` clause is the input-agreement invariant: read objects hold prefix values.
#[verifier::prophetic]
spec fn committed_executions<
    S: OptimisticCommitStore,
    F: Fn(&mut ReadView<S>) -> (R, Vec<(ObjId, S::Value)>),
    R,
>(
    committed: Seq<Execution<F, S::Value, R>>,
    tasks: Seq<F>,
    results: Seq<R>,
    log: Seq<Transaction>,
    initial: IMap<ObjId, S::Value>,
) -> bool {
    &&& committed.len() == results.len() == log.len()
    &&& committed.len() <= tasks.len()
    &&& forall|j: int|
        0 <= j < committed.len() ==> {
            let e = #[trigger] committed[j];
            &&& e.invoked::<S>()
            &&& e.task() == tasks[j]
            &&& e.task_id() == j
            &&& e.result() == results[j]
            &&& log[j].task_id == j
            &&& log[j].access_set == write_data_objs(e.writes())
            &&& reads_match(e.reads(), sequential_execution(log.take(j)).object_versions)
            &&& values_agree_on(
                e.input_state(),
                apply_committed(initial, committed.take(j)),
                write_data_objs(e.reads()),
            )
        }
}

/// Successful epoch output, with private evidence for committed executions and final versions.
#[verifier::reject_recursive_types(S)]
pub struct EpochOutput<S: OptimisticCommitStore, R, F> {
    pub store: StoreHandle<S, Optimistic>,
    pub results: Vec<R>,
    committed: Tracked<Seq<Execution<F, S::Value, R>>>,
    log: Ghost<Seq<Transaction>>,
    state: Ghost<ExecutionState>,
}

impl<S: OptimisticCommitStore, R, F> EpochOutput<S, R, F> where
    F: Fn(&mut ReadView<S>) -> (R, Vec<(ObjId, S::Value)>),
 {
    pub closed spec fn result_values(&self) -> Seq<R> {
        self.results@
    }

    pub closed spec fn log(&self) -> Seq<Transaction> {
        self.log@
    }

    pub closed spec fn storage_versions(&self) -> IMap<ObjId, SeqNum> {
        self.store.versions()
    }

    pub closed spec fn storage_values(&self) -> IMap<ObjId, S::Value> {
        self.store.values()
    }

    pub closed spec fn final_state(&self) -> ExecutionState {
        self.state@
    }

    /// Every input task has one committed execution and its result.
    /// Storage holds the result of applying their writes in input order.
    #[verifier::prophetic]
    pub closed spec fn completed(&self, tasks: Seq<F>, initial: IMap<ObjId, S::Value>) -> bool {
        let committed = self.committed@;
        &&& self.results.len() == tasks.len()
        &&& committed_executions::<S, F, R>(committed, tasks, self.results@, self.log@, initial)
        &&& self.store.values() == apply_committed(initial, committed)
    }

    pub fn results(&self) -> (results: &Vec<R>)
        ensures
            results@ == self.result_values(),
    {
        &self.results
    }

    /// Return storage; `clear_versions` prepares it for another epoch.
    pub fn into_store(self) -> (store: StoreHandle<S, Optimistic>)
        ensures
            store.values() == self.storage_values(),
            store.versions() == self.storage_versions(),
    {
        self.store
    }
}

/// Speculate one epoch while validating and committing transactions in input order.
/// Commits stay in `epoch_local_committed` until every speculation joins, then move into the store.
/// `epoch_local_committed` must share no state with the store.
/// After an error, it keeps the committed prefix, and `clear_versions` prepares it for reuse.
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
        store.versions() == IMap::<ObjId, SeqNum>::empty(),
        old(epoch_local_committed).versions() == IMap::<ObjId, SeqNum>::empty(),
        tasks.len() < MAX_VERSION - INITIAL_VERSION,
        forall|j: int, view: &mut ReadView<S>|
            0 <= j < tasks.len() ==> #[trigger] tasks@[j].requires((view,)),
    ensures
        out is Ok ==> out->Ok_0.completed(tasks@, store.values()),
        out is Ok ==> out->Ok_0.result_values().len() == tasks.len(),
        out is Ok ==> out->Ok_0.log().len() == tasks.len(),
        out is Ok ==> forall|j: int|
            0 <= j < tasks.len() ==> #[trigger] out->Ok_0.log()[j].task_id == j,
        out is Ok ==> out->Ok_0.final_state() == sequential_execution(out->Ok_0.log()),
        out is Ok ==> out->Ok_0.storage_versions() == out->Ok_0.final_state().object_versions,
        out is Ok ==> epoch_local_committed.versions() == IMap::<ObjId, SeqNum>::empty(),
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
    // Reuse one set so commits do not allocate per transaction.
    let mut access: HashSet<u64> = HashSet::new();

    let ghost handles = jobs@;
    let ghost mut log: Seq<Transaction> = Seq::empty();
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
            n < MAX_VERSION - INITIAL_VERSION,
            *shared == initial,
            results.len() == i,
            forall|j: int, view: &mut ReadView<S>|
                0 <= j < input.len() ==> #[trigger] input[j].requires((view,)),
            forall|j: int, out: (F, Speculation<F, S::Value, R>)|
                0 <= j < n && #[trigger] handles[j].predicate(out) ==> out.0 == input[j]
                    && out.1.from::<S>(input[j], j as nat, initial.values(), initial.versions()),
            versions_bounded(epoch_local_committed.versions(), i as int),
            layered(initial, *epoch_local_committed),
            initial.layered_values(*epoch_local_committed) == apply_committed(
                initial.values(),
                committed,
            ),
            committed_executions::<S, F, R>(committed, input, results@, log, initial.values()),
            log.len() == i,
            epoch_local_committed.versions() == sequential_execution(log).object_versions,
    {
        let joined = job.join();
        let mut next = None;
        if failure.is_none() {
            let ghost task = input[i as int];
            match accept_speculation(
                joined,
                &shared,
                epoch_local_committed,
                Ghost(task),
                Ghost(i as nat),
            ) {
                Ok(speculation) => next = Some(speculation),
                Err(error) => failure = Some(error),
            }
        }
        if let Some(speculation) = next {
            let Speculation { writes, result, execution, .. } = speculation;
            let ghost write_seq = writes@;
            commit_writes(Ghost(initial), epoch_local_committed, i as TaskId, writes, &mut access);

            proof {
                let ghost previous_log = log;
                let ghost previous_committed = committed;
                log =
                log.push(
                    Transaction { task_id: i as TaskId, access_set: write_data_objs(write_seq) },
                );
                committed.tracked_push(execution.get());
                assert(committed_outputs(committed).drop_last() =~= committed_outputs(
                    previous_committed,
                ));
                assert forall|j: int| 0 <= j <= i implies #[trigger] log.take(j)
                    == previous_log.take(j) && committed.take(j) == previous_committed.take(j) by {}
            }
            results.push(result);
            i += 1;
        }
    }
    if let Some(error) = failure {
        return Err(error);
    }
    finish_epoch(
        shared,
        epoch_local_committed,
        results,
        Tracked(committed),
        Ghost(log),
        Ghost(input),
    )
}

/// Keep a joined speculation whose reads match this epoch's commits; otherwise retry it.
/// No commit can race with the retry, so its reads need no second validation.
fn accept_speculation<
    S: OptimisticCommitStore,
    R,
    F: Fn(&mut ReadView<S>) -> (R, Vec<(ObjId, S::Value)>),
>(
    joined: Result<(F, Speculation<F, S::Value, R>), String>,
    store: &StoreHandle<S, Optimistic>,
    epoch_local_committed: &mut StoreHandle<S, Optimistic>,
    Ghost(task): Ghost<F>,
    Ghost(task_id): Ghost<nat>,
) -> (out: Result<Speculation<F, S::Value, R>, String>)
    requires
        joined matches Ok(joined) ==> joined.0 == task && joined.1.from::<S>(
            task,
            task_id,
            store.values(),
            store.versions(),
        ),
        forall|view: &mut ReadView<S>| #[trigger] task.requires((view,)),
        layered(*store, *old(epoch_local_committed)),
    ensures
        epoch_local_committed.values() == old(epoch_local_committed).values(),
        epoch_local_committed.versions() == old(epoch_local_committed).versions(),
        out matches Ok(speculation) ==> {
            let e = speculation.execution@;
            &&& speculation.wf()
            &&& e.invoked::<S>()
            &&& e.task() == task
            &&& e.task_id() == task_id
            &&& reads_match(e.reads(), epoch_local_committed.versions())
            &&& values_agree_on(
                e.input_state(),
                store.layered_values(*epoch_local_committed),
                write_data_objs(e.reads()),
            )
        },
{
    let (callback, speculation) = match joined {
        Ok(joined) => joined,
        Err(error) => return Err(error),
    };
    if validate_reads(epoch_local_committed, &speculation.reads) {
        return Ok(speculation);
    }
    match retry_speculation(store, epoch_local_committed, callback, Ghost(task_id)) {
        Ok((_, replacement)) => Ok(replacement),
        Err(error) => Err(error),
    }
}

/// Merge this epoch's commits into the reclaimed store and package the epoch output.
fn finish_epoch<
    S: OptimisticCommitStore,
    R,
    F: Fn(&mut ReadView<S>) -> (R, Vec<(ObjId, S::Value)>),
>(
    shared: Arc<StoreHandle<S, Optimistic>>,
    epoch_local_committed: &mut StoreHandle<S, Optimistic>,
    results: Vec<R>,
    Tracked(committed): Tracked<Seq<Execution<F, S::Value, R>>>,
    Ghost(log): Ghost<Seq<Transaction>>,
    Ghost(tasks): Ghost<Seq<F>>,
) -> (out: Result<EpochOutput<S, R, F>, String>)
    requires
        committed.len() == tasks.len(),
        committed_executions::<S, F, R>(committed, tasks, results@, log, (*shared).values()),
        layered(*shared, *old(epoch_local_committed)),
        (*shared).layered_values(*old(epoch_local_committed)) == apply_committed(
            (*shared).values(),
            committed,
        ),
        old(epoch_local_committed).versions() == sequential_execution(log).object_versions,
    ensures
        out is Ok ==> out->Ok_0.completed(tasks, (*shared).values()),
        out is Ok ==> out->Ok_0.result_values().len() == tasks.len(),
        out is Ok ==> out->Ok_0.log().len() == tasks.len(),
        out is Ok ==> forall|j: int|
            0 <= j < tasks.len() ==> #[trigger] out->Ok_0.log()[j].task_id == j,
        out is Ok ==> out->Ok_0.final_state() == sequential_execution(out->Ok_0.log()),
        out is Ok ==> out->Ok_0.storage_versions() == out->Ok_0.final_state().object_versions,
        out is Ok ==> epoch_local_committed.versions() == IMap::<ObjId, SeqNum>::empty(),
{
    // All workers have joined, so the validator owns the store and can merge into it.
    let mut store = match reclaim_store(shared) {
        Ok(store) => store,
        Err(error) => return Err(error),
    };
    store.merge(epoch_local_committed);

    let ghost state;
    proof {
        lemma_sequential_execution_executed_tasks(log);
        assert(store.versions() =~= sequential_execution(log).object_versions);
        assert forall|j: int| 0 <= j < tasks.len() implies #[trigger] log[j].task_id == j by {
            assert(committed[j].task_id() == j);
        }
        state =
        ExecutionState { object_versions: store.versions(), executed_tasks: log_task_ids(log) };
    }

    Ok(
        EpochOutput {
            store,
            results,
            committed: Tracked(committed),
            log: Ghost(log),
            state: Ghost(state),
        },
    )
}

} // verus!
