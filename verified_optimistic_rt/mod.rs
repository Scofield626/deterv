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
use crate::framework::spec::task::{agrees_on, apply_outputs, TaskOutput};
use crate::framework::store::{write_data_objs, StoreHandle, Versioned, VersionedCommitStore};
use crate::framework::types::*;
use crate::verified_rt::pool::TrustedPool;
mod commit;
mod speculation;
mod store;
mod validation;
mod workers;
use commit::{commit_writes, unwritten, versions_bounded};
pub use speculation::{agrees_on_reads, fresh_invocation, read_deterministic, ReadView};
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
spec fn committed_outputs<F, V, R>(executions: Seq<Execution<F, V, R>>) -> Seq<TaskOutput<V, R>> {
    executions.map_values(|e: Execution<F, V, R>| (e.result(), e.writes()))
}

/// Values after applying each execution's writes in input order.
spec fn apply_executions<F, V, R>(
    values: IMap<ObjId, V>,
    executions: Seq<Execution<F, V, R>>,
) -> IMap<ObjId, V> {
    apply_outputs(values, committed_outputs(executions))
}

/// Values after applying each output's writes in order.
pub open spec fn serial_values<V, R>(
    values: IMap<ObjId, V>,
    outputs: Seq<(R, Seq<(ObjId, V)>)>,
) -> IMap<ObjId, V>
    decreases outputs.len(),
{
    if outputs.len() == 0 {
        values
    } else {
        apply_writes(serial_values(values, outputs.drop_last()), outputs.last().1)
    }
}

/// Each task, run alone on the values its predecessors left, returns its output.
#[verifier::prophetic]
pub open spec fn serial_run<S: VersionedCommitStore, F, R>(
    tasks: Seq<F>,
    initial: IMap<ObjId, S::Value>,
    outputs: Seq<(R, Seq<(ObjId, S::Value)>)>,
) -> bool where F: Fn(&mut ReadView<S>) -> (R, Vec<(ObjId, S::Value)>) {
    &&& outputs.len() == tasks.len()
    &&& forall|j: int|
        0 <= j < tasks.len() ==> fresh_invocation::<S, F, R>(
            tasks[j],
            serial_values(initial, outputs.take(j)),
            #[trigger] outputs[j],
        )
}

/// Each committed execution read the versions and values left by the preceding log prefix.
#[verifier::prophetic]
spec fn committed_executions<
    S: VersionedCommitStore,
    F: Fn(&mut ReadView<S>) -> (R, Vec<(ObjId, S::Value)>),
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
            &&& agrees_on(
                e.input_state(),
                apply_executions(initial, executions.take(j)),
                write_data_objs(e.reads()),
            )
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
        let executions = self.executions@;
        &&& self.results.len() == tasks.len()
        &&& committed_executions::<S, F, R>(executions, tasks, self.results@, self.log@, initial)
        &&& self.store.values() == apply_executions(initial, executions)
    }

    /// Every serial run of the tasks returns these results and leaves these storage values.
    #[verifier::prophetic]
    pub open spec fn serializes(&self, tasks: Seq<F>, initial: IMap<ObjId, S::Value>) -> bool {
        forall|outputs: Seq<(R, Seq<(ObjId, S::Value)>)>| #[trigger]
            serial_run::<S, F, R>(tasks, initial, outputs) ==> serial_values(initial, outputs)
                == self.storage_values() && forall|j: int|
                0 <= j < outputs.len() ==> #[trigger] outputs[j].0 == self.result_values()[j]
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

/// A serial run of read-deterministic tasks repeats the committed executions.
proof fn lemma_serial_prefix<
    S: VersionedCommitStore,
    F: Fn(&mut ReadView<S>) -> (R, Vec<(ObjId, S::Value)>),
    R,
>(
    executions: Seq<Execution<F, S::Value, R>>,
    tasks: Seq<F>,
    results: Seq<R>,
    log: Seq<Transaction>,
    initial: IMap<ObjId, S::Value>,
    outputs: Seq<(R, Seq<(ObjId, S::Value)>)>,
    j: int,
)
    requires
        committed_executions::<S, F, R>(executions, tasks, results, log, initial),
        executions.len() == tasks.len(),
        forall|i: int| 0 <= i < tasks.len() ==> read_deterministic::<S, F, R>(#[trigger] tasks[i]),
        serial_run::<S, F, R>(tasks, initial, outputs),
        0 <= j <= tasks.len(),
    ensures
        serial_values(initial, outputs.take(j)) == apply_executions(initial, executions.take(j)),
        forall|i: int| 0 <= i < j ==> #[trigger] outputs[i] == (results[i], executions[i].writes()),
    decreases j,
{
    if j > 0 {
        let k = j - 1;
        lemma_serial_prefix(executions, tasks, results, log, initial, outputs, k);
        let e = executions[k];
        e.lemma_deterministic::<S>(serial_values(initial, outputs.take(k)), outputs[k]);
        assert(outputs.take(j).drop_last() == outputs.take(k));
        assert(executions.take(j).drop_last() == executions.take(k));
    }
}

/// Speculate one epoch, then validate and commit transactions in input order.
/// Serial results assume `read_deterministic` callbacks; no bypass access remains an assumption.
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
        out is Ok && (forall|j: int|
            0 <= j < tasks.len() ==> read_deterministic::<S, F, R>(#[trigger] tasks@[j]))
            ==> out->Ok_0.serializes(tasks@, store.values()),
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
    let tracked mut executions: Seq<Execution<F, S::Value, R>> = Seq::tracked_empty();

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
            store.values() == apply_executions(initial.values(), executions),
            committed_executions::<S, F, R>(executions, input, results@, log, initial.values()),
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
            let ghost previous_executions = executions;
            log =
            log.push(Transaction { task_id: i as TaskId, access_set: write_data_objs(write_seq) });
            executions.tracked_push(execution.get());
            assert(committed_outputs(executions).drop_last() =~= committed_outputs(
                previous_executions,
            ));
            assert forall|j: int| 0 <= j <= i implies #[trigger] log.take(j) == previous_log.take(j)
                && executions.take(j) == previous_executions.take(j) by {}
        }
        results.push(result);
        i += 1;
    }

    let ghost state;
    proof {
        lemma_sequential_execution_executed_tasks(log);
        assert forall|j: int| 0 <= j < input.len() implies #[trigger] log[j].task_id == j by {
            assert(executions[j].task_id() == j);
        }
        state =
        ExecutionState { object_versions: store.versions(), executed_tasks: log_task_ids(log) };
        // Read determinism lets each serial invocation repeat its committed execution.
        assert forall|outputs: Seq<(R, Seq<(ObjId, S::Value)>)>|
            (forall|j: int|
                0 <= j < input.len() ==> read_deterministic::<S, F, R>(#[trigger] input[j]))
                && #[trigger] serial_run::<S, F, R>(
                input,
                initial.values(),
                outputs,
            ) implies serial_values(initial.values(), outputs) == store.values() && forall|j: int|
            0 <= j < outputs.len() ==> #[trigger] outputs[j].0 == results@[j] by {
            let n = input.len() as int;
            lemma_serial_prefix(executions, input, results@, log, initial.values(), outputs, n);
            assert(outputs.take(n) == outputs);
            assert(executions.take(n) == executions);
        }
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
