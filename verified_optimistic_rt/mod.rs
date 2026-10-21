#![verifier::deprecated_postcondition_mut_ref_style(true)]
//! Speculate concurrently while validating and committing transactions in input order.
//!
//! All initial invocations read the epoch-start store; commits go to an overlay until the epoch ends.
//! The coordinator retries stale invocations against the committed prefix, then applies their writes.
//! Successful output connects each result to its invocation and storage to the ordered commits.
use crate::framework::spec::sequential::{
    lemma_sequential_execution_executed_tasks, log_task_ids, sequential_execution, ExecutionState,
    Transaction,
};
use crate::framework::store::{
    apply_writes, write_data_objs, StoreHandle, Versioned, VersionedCommitStore,
};
use crate::framework::types::*;
use crate::verified_rt::pool::TrustedPool;
mod commit;
mod speculation;
mod store;
mod validation;
mod workers;
use commit::{commit_writes, versions_bounded};
pub use speculation::ReadView;
use speculation::{layered, Execution, Speculation};
use std::collections::HashSet;
use std::sync::Arc;
pub use store::InMemoryVersionedStore;
use validation::{reads_match, validate_reads};
use vstd::prelude::*;
use workers::{reclaim_store, retry_speculation, submit_epoch};

verus! {

broadcast use {vstd::seq::group_seq_lemmas, vstd::seq_lib::group_seq_properties};

/// Values after applying each execution's writes in input order.
spec fn apply_executions<F, V, R>(
    values: IMap<ObjId, V>,
    executions: Seq<Execution<F, V, R>>,
) -> IMap<ObjId, V>
    decreases executions.len(),
{
    if executions.len() == 0 {
        values
    } else {
        apply_writes(
            apply_executions(values, executions.drop_last()),
            executions[executions.len() - 1].writes(),
        )
    }
}

/// Each committed execution read the versions and values left by the preceding log prefix.
spec fn committed_executions<
    S: VersionedCommitStore,
    F: Fn(&ReadView<S>) -> (R, Vec<(ObjId, S::Value)>),
    R,
>(
    executions: Seq<Execution<F, S::Value, R>>,
    tasks: Seq<F>,
    results: Seq<R>,
    log: Seq<Transaction>,
    initial: IMap<ObjId, S::Value>,
) -> bool {
    &&& executions.len() == results.len() == log.len()
    &&& executions.len() <= tasks.len()
    &&& forall|j: int|
        0 <= j < executions.len() ==> {
            let e = #[trigger] executions[j];
            &&& e.invoked::<S>()
            &&& e.task() == tasks[j]
            &&& e.task_id() == j
            &&& e.result() == results[j]
            &&& log[j].task_id == j
            &&& log[j].access_set == write_data_objs(e.writes())
            &&& reads_match(e.reads(), sequential_execution(log.take(j)).object_versions)
            &&& forall|k: int|
                #![trigger e.reads()[k]]
                0 <= k < e.reads().len() ==> e.input_state().get(e.reads()[k].0)
                    == apply_executions(initial, executions.take(j)).get(e.reads()[k].0)
        }
}

/// Successful epoch output, with private evidence for committed executions and final versions.
#[verifier::reject_recursive_types(S)]
pub struct EpochOutput<S: VersionedCommitStore, R, F> {
    pub store: StoreHandle<S, Versioned>,
    pub results: Vec<R>,
    executions: Tracked<Seq<Execution<F, S::Value, R>>>,
    log: Ghost<Seq<Transaction>>,
    state: Ghost<ExecutionState>,
}

impl<S: VersionedCommitStore, R, F> EpochOutput<S, R, F> where
    F: Fn(&ReadView<S>) -> (R, Vec<(ObjId, S::Value)>),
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

    pub closed spec fn final_state(&self) -> ExecutionState {
        self.state@
    }

    /// Every input task has one committed execution and its result.
    /// Storage holds the result of applying their writes in input order.
    pub closed spec fn completed(&self, tasks: Seq<F>, initial: IMap<ObjId, S::Value>) -> bool {
        let executions = self.executions@;
        &&& self.results.len() == tasks.len()
        &&& committed_executions::<S, F, R>(executions, tasks, self.results@, self.log@, initial)
        &&& self.store.values() == apply_executions(initial, executions)
    }

    /// Return storage; `clear_versions` prepares it for another epoch.
    pub fn into_store(self) -> StoreHandle<S, Versioned> {
        self.store
    }
}

/// Speculate one epoch while validating and committing transactions in input order.
/// Commits stay in `overlay` until every speculation has joined, then move into the store.
/// The overlay must share no state with the store. After an error, it keeps the committed
/// prefix, and `clear_versions` prepares it for reuse.
/// A storage panic can unwind before later speculations join; they finish on `pool`.
/// Task determinism and no bypass access remain application assumptions.
pub fn run_epoch<
    S: VersionedCommitStore + 'static,
    R: Send + 'static,
    F: Fn(&ReadView<S>) -> (R, Vec<(ObjId, S::Value)>) + Send + 'static,
>(
    store: StoreHandle<S, Versioned>,
    overlay: &mut StoreHandle<S, Versioned>,
    pool: &TrustedPool,
    tasks: Vec<F>,
) -> (out: Result<EpochOutput<S, R, F>, String>) where S::Value: 'static
    requires
        store.versions() == IMap::<ObjId, SeqNum>::empty(),
        old(overlay).versions() == IMap::<ObjId, SeqNum>::empty(),
        tasks.len() < MAX_VERSION - INITIAL_VERSION,
        forall|j: int, view: &ReadView<S>|
            0 <= j < tasks.len() ==> #[trigger] tasks@[j].requires((view,)),
    ensures
        out is Ok ==> out->Ok_0.completed(tasks@, store.values()),
        out is Ok ==> out->Ok_0.result_values().len() == tasks.len(),
        out is Ok ==> out->Ok_0.log().len() == tasks.len(),
        out is Ok ==> forall|j: int|
            0 <= j < tasks.len() ==> #[trigger] out->Ok_0.log()[j].task_id == j,
        out is Ok ==> out->Ok_0.final_state() == sequential_execution(out->Ok_0.log()),
        out is Ok ==> out->Ok_0.storage_versions() == out->Ok_0.final_state().object_versions,
        out is Ok ==> overlay.versions() == IMap::<ObjId, SeqNum>::empty(),
{
    let ghost initial = store;
    let ghost input = tasks@;

    // Submit all tasks before committing, so workers speculate while the coordinator commits.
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
    let tracked mut executions: Seq<Execution<F, S::Value, R>> = Seq::tracked_empty();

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
            forall|j: int, view: &ReadView<S>|
                0 <= j < input.len() ==> #[trigger] input[j].requires((view,)),
            forall|j: int, out: (F, Speculation<F, S::Value, R>)|
                0 <= j < n && #[trigger] handles[j].predicate(out) ==> out.0 == input[j]
                    && out.1.from::<S>(input[j], j as nat, initial.values(), initial.versions()),
            versions_bounded(overlay.versions(), i as int),
            layered(initial, *overlay),
            initial.layered_values(*overlay) == apply_executions(initial.values(), executions),
            committed_executions::<S, F, R>(executions, input, results@, log, initial.values()),
            log.len() == i,
            overlay.versions() == sequential_execution(log).object_versions,
    {
        let joined = job.join();
        let mut next = None;
        if failure.is_none() {
            match joined {
                Ok((task, speculation)) => {
                    if validate_reads(overlay, &speculation.reads) {
                        next = Some(speculation);
                    } else {
                        // No commit can race with this retry, so its reads need no second validation.
                        match retry_speculation(&shared, overlay, task, Ghost(i as nat)) {
                            Ok((_, replacement)) => next = Some(replacement),
                            Err(error) => failure = Some(error),
                        }
                    }
                },
                Err(error) => failure = Some(error),
            }
        }
        if let Some(speculation) = next {
            let Speculation { writes, result, execution, .. } = speculation;
            let ghost write_seq = writes@;
            commit_writes(Ghost(initial), overlay, i as TaskId, writes, &mut access);

            proof {
                let ghost previous_log = log;
                let ghost previous_executions = executions;
                log =
                log.push(
                    Transaction { task_id: i as TaskId, access_set: write_data_objs(write_seq) },
                );
                executions.tracked_push(execution.get());
                assert(executions.drop_last() == previous_executions);
                assert forall|j: int| 0 <= j <= i implies #[trigger] log.take(j)
                    == previous_log.take(j) && executions.take(j) == previous_executions.take(
                    j,
                ) by {}
            }
            results.push(result);
            i += 1;
        }
    }
    if let Some(error) = failure {
        return Err(error);
    }
    // Every worker has joined, so the coordinator owns the store and can merge the overlay.

    let mut store = match reclaim_store(shared) {
        Ok(store) => store,
        Err(error) => return Err(error),
    };
    store.merge(overlay);

    let ghost state;
    proof {
        lemma_sequential_execution_executed_tasks(log);
        assert(store.versions() =~= sequential_execution(log).object_versions);
        assert forall|j: int| 0 <= j < input.len() implies #[trigger] log[j].task_id == j by {
            assert(executions[j].task_id() == j);
        }
        state =
        ExecutionState { object_versions: store.versions(), executed_tasks: log_task_ids(log) };
    }

    Ok(
        EpochOutput {
            store,
            results,
            executions: Tracked(executions),
            log: Ghost(log),
            state: Ghost(state),
        },
    )
}

} // verus!
