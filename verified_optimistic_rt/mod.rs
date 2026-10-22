//! Speculate concurrently, then validate and commit transactions in input order.
//!
//! All initial invocations read the epoch-start state before any commit.
//! The coordinator retries stale invocations against the committed prefix, then applies their writes.
//! Successful output connects each result to its invocation and storage to the ordered commits.
#![verifier::deprecated_postcondition_mut_ref_style(true)]
use crate::framework::spec::sequential::{
    lemma_sequential_execution_executed_tasks, log_task_ids, sequential_execution, ExecutionState,
    Transaction,
};
use crate::framework::spec::task::{
    execution_outputs, lemma_task_value_refinement, reads_determine_output, sequential_outputs,
    values_after, values_agree_on, TaskExecution, TaskOutput, TaskSemantics,
};
use crate::framework::store::{write_data_objs, StoreHandle, Versioned, VersionedCommitStore};
use crate::framework::types::*;
use crate::verified_rt::pool::TrustedPool;
mod commit;
mod speculation;
mod store;
mod validation;
mod workers;
use commit::{commit_writes, unwritten, versions_bounded};
pub use speculation::{deterministic_optimistic_task, ReadView};
use speculation::{Execution, Speculation};
use std::collections::HashSet;
use std::sync::Arc;
pub use store::InMemoryVersionedStore;
use validation::{reads_match, validate_reads};
use vstd::prelude::*;
use workers::{reclaim_store, speculate_epoch, submit_speculation};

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
    S: VersionedCommitStore,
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

/// Deterministic callbacks' committed executions produce the sequential specification's outputs.
proof fn lemma_sequential_outputs<
    S: VersionedCommitStore,
    F: Fn(&mut ReadView<S>) -> (R, Vec<(ObjId, S::Value)>),
    R,
>(
    committed: Seq<Execution<F, S::Value, R>>,
    tasks: Seq<F>,
    results: Seq<R>,
    log: Seq<Transaction>,
    initial: IMap<ObjId, S::Value>,
    semantics: Seq<TaskSemantics<S::Value, R>>,
)
    requires
        committed_executions::<S, F, R>(committed, tasks, results, log, initial),
        committed.len() == tasks.len() == semantics.len(),
        forall|j: int|
            0 <= j < tasks.len() ==> #[trigger] deterministic_optimistic_task::<S, F, R>(
                tasks[j],
                semantics[j],
            ),
    ensures
        committed_outputs(committed) == sequential_outputs(initial, semantics),
{
    // Record each committed execution for the shared theorem.
    let records = committed.map_values(
        |e: Execution<F, S::Value, R>|
            TaskExecution {
                inputs: e.input_state(),
                reads: write_data_objs(e.reads()),
                output: TaskOutput { result: e.result(), writes: e.writes() },
            },
    );
    assert forall|i: int| 0 <= i < records.len() implies {
        &&& #[trigger] records[i].output == semantics[i](records[i].inputs)
        &&& reads_determine_output(semantics[i], records[i].inputs, records[i].reads)
        &&& values_agree_on(
            records[i].inputs,
            values_after(initial, execution_outputs(records.take(i))),
            records[i].reads,
        )
    } by {
        committed[i].lemma_matches_semantics::<S>(semantics[i]);
        assert(execution_outputs(records.take(i)) =~= committed_outputs(committed.take(i)));
    }
    lemma_task_value_refinement(initial, semantics, records);
}

/// Successful epoch output, with private evidence for committed executions and final versions.
#[verifier::reject_recursive_types(S)]
pub struct EpochOutput<S: VersionedCommitStore, R, F> {
    pub store: StoreHandle<S, Versioned>,
    pub results: Vec<R>,
    committed: Tracked<Seq<Execution<F, S::Value, R>>>,
    log: Ghost<Seq<Transaction>>,
    state: Ghost<ExecutionState>,
}

impl<S: VersionedCommitStore, R, F> EpochOutput<S, R, F> where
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

    /// For deterministic callbacks, results and storage values equal their sequential outputs.
    #[verifier::prophetic]
    pub open spec fn serializes(&self, tasks: Seq<F>, initial: IMap<ObjId, S::Value>) -> bool {
        forall|semantics: Seq<TaskSemantics<S::Value, R>>|
            #![trigger sequential_outputs(initial, semantics)]
            semantics.len() == tasks.len() && (forall|j: int|
                0 <= j < tasks.len() ==> #[trigger] deterministic_optimistic_task::<S, F, R>(
                    tasks[j],
                    semantics[j],
                )) ==> {
                let outputs = sequential_outputs(initial, semantics);
                &&& self.result_values() == outputs.map_values(
                    |o: TaskOutput<S::Value, R>| o.result,
                )
                &&& self.storage_values() == values_after(initial, outputs)
            }
    }

    pub fn results(&self) -> (results: &Vec<R>)
        ensures
            results@ == self.result_values(),
    {
        &self.results
    }

    /// Return storage; `clear_versions` prepares it for another epoch.
    pub fn into_store(self) -> (store: StoreHandle<S, Versioned>)
        ensures
            store.values() == self.storage_values(),
            store.versions() == self.storage_versions(),
    {
        self.store
    }
}

/// Speculate one epoch, then validate and commit transactions in input order.
/// Sequential results assume deterministic callbacks; no bypass access remains an assumption.
pub fn run_epoch<
    S: VersionedCommitStore + 'static,
    R: Send + 'static,
    F: Fn(&mut ReadView<S>) -> (R, Vec<(ObjId, S::Value)>) + Send + 'static,
>(store: StoreHandle<S, Versioned>, pool: &TrustedPool, tasks: Vec<F>) -> (out: Result<
    EpochOutput<S, R, F>,
    String,
>) where S::Value: 'static
    requires
        store.versions() == IMap::<ObjId, SeqNum>::empty(),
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
        out is Ok ==> out->Ok_0.serializes(tasks@, store.values()),
{
    let ghost initial = store;
    let ghost input = tasks@;

    // Finish all initial speculation before recovering exclusive storage ownership.
    let n = tasks.len();
    let store = Arc::new(store);
    let speculations = match speculate_epoch(&store, pool, tasks) {
        Ok(speculations) => speculations,
        Err(error) => return Err(error),
    };

    let mut store = match reclaim_store(store) {
        Ok(store) => store,
        Err(error) => return Err(error),
    };
    let mut results = Vec::new();
    let mut i: usize = 0;
    // Reuse one set so commits do not allocate per transaction.
    let mut access: HashSet<u64> = HashSet::new();

    let ghost outputs = speculations@;
    let ghost mut log: Seq<Transaction> = Seq::empty();
    // One record per task: the attempt that committed; attempts that failed validation are dropped.
    let tracked mut committed: Seq<Execution<F, S::Value, R>> = Seq::tracked_empty();

    // Validate, retry if needed, and commit each task in input order.
    for output in commit: speculations.into_iter()
        invariant
            commit.seq() == outputs,
            i == commit.index(),
            i <= n,
            n == input.len() == outputs.len(),
            n < MAX_VERSION - INITIAL_VERSION,
            results.len() == i,
            forall|j: int, view: &mut ReadView<S>|
                0 <= j < input.len() ==> #[trigger] input[j].requires((view,)),
            forall|j: int|
                #![trigger outputs[j]]
                0 <= j < n ==> {
                    &&& outputs[j].0 == input[j]
                    &&& outputs[j].1.from::<S>(input[j], j as nat, initial)
                },
            versions_bounded(store.versions(), i as int),
            initial.versions() == IMap::<ObjId, SeqNum>::empty(),
            unwritten(store, initial),
            store.values() == apply_committed(initial.values(), committed),
            committed_executions::<S, F, R>(committed, input, results@, log, initial.values()),
            log.len() == i,
            store.versions() == sequential_execution(log).object_versions,
    {
        let (task, mut speculation) = output;
        if !validate_reads(&mut store, &speculation.reads) {
            // No commit can race with this retry, so its reads need no second validation.
            let shared = Arc::new(store);
            let retried = submit_speculation(&shared, pool, task, Ghost(i as nat)).join();
            store =
            match reclaim_store(shared) {
                Ok(store) => store,
                Err(error) => return Err(error),
            };
            speculation =
            match retried {
                Ok((_, replacement)) => replacement,
                Err(error) => return Err(error),
            };
        }
        let Speculation { writes, result, execution, .. } = speculation;
        let ghost write_seq = writes@;
        commit_writes(&mut store, i as TaskId, writes, &mut access);

        proof {
            let ghost previous_log = log;
            let ghost previous_committed = committed;
            log =
            log.push(Transaction { task_id: i as TaskId, access_set: write_data_objs(write_seq) });
            committed.tracked_push(execution.get());
            assert(committed_outputs(committed).drop_last() =~= committed_outputs(
                previous_committed,
            ));
            assert forall|j: int| 0 <= j <= i implies #[trigger] log.take(j) == previous_log.take(j)
                && committed.take(j) == previous_committed.take(j) by {}
        }
        results.push(result);
        i += 1;
    }

    let ghost state;
    proof {
        lemma_sequential_execution_executed_tasks(log);
        assert forall|j: int| 0 <= j < input.len() implies #[trigger] log[j].task_id == j by {
            assert(committed[j].task_id() == j);
        }
        state =
        ExecutionState { object_versions: store.versions(), executed_tasks: log_task_ids(log) };
        // The shared theorem gives sequential outputs for any deterministic specification.
        assert forall|semantics: Seq<TaskSemantics<S::Value, R>>|
            semantics.len() == input.len() && (forall|j: int|
                0 <= j < input.len() ==> #[trigger] deterministic_optimistic_task::<S, F, R>(
                    input[j],
                    semantics[j],
                )) implies {
            let outputs = #[trigger] sequential_outputs(initial.values(), semantics);
            &&& results@ == outputs.map_values(|o: TaskOutput<S::Value, R>| o.result)
            &&& store.values() == values_after(initial.values(), outputs)
        } by {
            lemma_sequential_outputs(committed, input, results@, log, initial.values(), semantics);
        }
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
