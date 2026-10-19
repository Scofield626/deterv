#![verifier::deprecated_postcondition_mut_ref_style(true)]
//! Speculate concurrently, then validate and commit transactions in input order.
use crate::framework::spec::sequential::{
    lemma_sequential_execution_executed_tasks, log_task_ids, sequential_execution, ExecutionState,
    Transaction,
};
use crate::framework::spec::versions::advance_head;
use crate::framework::store::{
    apply_writes, write_data_objs, StoreHandle, Versioned, VersionedCommitStore,
};
use crate::framework::types::*;
use crate::verified_rt::pool::{LocalFuture, PoolHandle, TrustedPool};
mod speculation;
mod store;
mod validation;
pub use speculation::ReadView;
use speculation::{speculate, Execution, Speculation};
use std::collections::HashSet;
use std::sync::Arc;
pub use store::InMemoryVersionedStore;
use validation::{reads_match, validate_reads};
use vstd::prelude::*;
use vstd::std_specs::hash::*;

verus! {

broadcast use {group_hash_axioms, vstd::seq::group_seq_lemmas, vstd::seq_lib::group_seq_properties};

spec fn objects(keys: Set<u64>) -> ISet<ObjId> {
    ISet::new(|o: ObjId| keys.contains(o.id))
}

// Each commit increases an object's version once if it writes that object.
// After `committed` commits, every version-map entry is between
// INITIAL_VERSION + 1 and INITIAL_VERSION + committed.
spec fn bounded(versions: IMap<ObjId, SeqNum>, committed: int) -> bool {
    forall|o: ObjId| #[trigger]
        versions.contains_key(o) ==> 0 < versions[o].value - INITIAL_VERSION <= committed
}

// Objects absent from the version map still have their epoch-start values.
// Commits can change other objects; this predicate only constrains objects without a version entry.
// For example, committing a write to x leaves an unwritten y at its initial value.
spec fn unwritten<S: VersionedCommitStore>(
    store: StoreHandle<S, Versioned>,
    initial: StoreHandle<S, Versioned>,
) -> bool {
    forall|o: ObjId|
        !#[trigger] store.versions().contains_key(o) ==> store.values().get(o)
            == initial.values().get(o)
}

/// Join every initial speculation before committing, even when a worker fails.
/// Joining in input order overlaps the joins with the remaining speculation.
fn speculate_epoch<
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
    let n = tasks.len();
    let ghost input = tasks@;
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

/// Both initial execution and retry use the same invocation contract.
fn submit_speculation<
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
fn reclaim_store<S>(shared: Arc<S>) -> (out: Result<S, String>)
    ensures
        out is Ok ==> out->Ok_0 == *shared,
{
    Arc::try_unwrap(shared).map_err(|_| "storage still shared after joining workers".to_string())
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
            &&& (j == 0 ==> e.input_state() == initial)
            &&& log[j].task_id == j
            &&& log[j].access_set == write_data_objs(e.writes())
            &&& reads_match(e.reads(), sequential_execution(log.take(j)).object_versions)
            &&& forall|k: int|
                #![trigger e.reads()[k]]
                0 <= k < e.reads().len() ==> e.input_state().get(e.reads()[k].0)
                    == apply_executions(initial, executions.take(j)).get(e.reads()[k].0)
        }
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

    pub closed spec fn storage_values(&self) -> IMap<ObjId, S::Value> {
        self.store.values()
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

    /// A one-task epoch applies the callback's exact output from the initial values.
    pub proof fn single_task_output(&self, task: F, initial: IMap<ObjId, S::Value>)
        requires
            self.completed(seq![task], initial),
        ensures
            exists|view: &ReadView<S>, output: (R, Vec<(ObjId, S::Value)>)|
                {
                    &&& #[trigger] task.ensures((view,), output)
                    &&& view.values() == initial
                    &&& self.result_values() == seq![output.0]
                    &&& self.storage_values() == apply_writes(initial, output.1@)
                },
    {
        let executions = self.executions@;
        assert(executions[0].invoked::<S>());
        assert(self.result_values() =~= seq![executions[0].result()]);
        assert(executions.drop_last() =~= Seq::empty());
        reveal_with_fuel(apply_executions, 2);
    }

    /// Return storage and results while preserving their verified values.
    pub fn into_parts(self) -> (out: (StoreHandle<S, Versioned>, Vec<R>))
        ensures
            out.0.values() == self.storage_values(),
            out.1@ == self.result_values(),
    {
        (self.store, self.results)
    }

    /// Return storage; `clear_versions` prepares it for another epoch.
    pub fn into_store(self) -> StoreHandle<S, Versioned> {
        self.store
    }
}

/// Speculate one epoch, then validate and commit transactions in input order.
/// Task determinism and no bypass access remain application assumptions.
pub fn run_epoch<
    S: VersionedCommitStore + 'static,
    R: Send + 'static,
    F: Fn(&ReadView<S>) -> (R, Vec<(ObjId, S::Value)>) + Send + 'static,
>(store: StoreHandle<S, Versioned>, pool: &TrustedPool, tasks: Vec<F>) -> (out: Result<
    EpochOutput<S, R, F>,
    String,
>) where S::Value: 'static
    requires
        store.versions() == IMap::<ObjId, SeqNum>::empty(),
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
{
    let ghost initial = store;
    let n = tasks.len();
    let ghost input = tasks@;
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
    // Reuse one set so commits do not allocate per transaction.
    let mut access: HashSet<u64> = HashSet::new();
    let ghost mut log: Seq<Transaction> = Seq::empty();
    let tracked mut executions: Seq<Execution<F, S::Value, R>> = Seq::tracked_empty();
    let ghost outputs = speculations@;
    let mut i: usize = 0;
    for output in commit: speculations.into_iter()
        invariant
            commit.seq() == outputs,
            i == commit.index(),
            i <= n,
            n == input.len() == outputs.len(),
            n < MAX_VERSION - INITIAL_VERSION,
            results.len() == i,
            forall|j: int, view: &ReadView<S>|
                0 <= j < input.len() ==> #[trigger] input[j].requires((view,)),
            forall|j: int|
                #![trigger outputs[j]]
                0 <= j < n ==> {
                    &&& outputs[j].0 == input[j]
                    &&& outputs[j].1.from::<S>(input[j], j as nat, initial)
                },
            bounded(store.versions(), i as int),
            initial.versions() == IMap::<ObjId, SeqNum>::empty(),
            unwritten(store, initial),
            store.values() == apply_executions(initial.values(), executions),
            committed_executions::<S, F, R>(executions, input, results@, log, initial.values()),
            log.len() == i,
            store.versions() == sequential_execution(log).object_versions,
    {
        let (task, mut speculation) = output;
        if !validate_reads(&mut store, &speculation.reads) {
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
        let ghost prior_versions = store.versions();
        let ghost prior_values = store.values();
        let ghost write_seq = writes@;

        // Advance each written object once while applying writes in order.
        access.clear();
        for write in iter: writes.into_iter()
            invariant
                iter.seq() == write_seq,
                i < MAX_VERSION - INITIAL_VERSION,
                bounded(prior_versions, i as int),
                unwritten(store, initial),
                store.values() == apply_writes(prior_values, write_seq.take(iter.index() as int)),
                store.versions() == advance_head(prior_versions, objects(access@)),
                objects(access@).subset_of(write_data_objs(write_seq)),
                forall|j: int|
                    0 <= j < iter.index() ==> access@.contains(#[trigger] write_seq[j].0.id),
        {
            let ghost k = iter.index() as int;
            let (object, value) = write;
            if access.insert(object.id) {
                store.write_advance(i as TaskId, object, value);
            } else {
                store.write(i as TaskId, object, value);
            }
            assert(write_seq.take(k + 1).drop_last() =~= write_seq.take(k));
        }
        proof {
            assert(objects(access@) =~= write_data_objs(write_seq));
            let ghost previous_log = log;
            let ghost previous_executions = executions;
            log = log.push(Transaction { task_id: i as TaskId, access_set: objects(access@) });
            executions.tracked_push(execution.get());
            assert(executions.drop_last() == previous_executions);
            assert forall|j: int| 0 <= j <= i implies #[trigger] log.take(j) == previous_log.take(j)
                && executions.take(j) == previous_executions.take(j) by {}
        }
        results.push(result);
        i += 1;
    }
    proof {
        lemma_sequential_execution_executed_tasks(log);
        assert forall|j: int| 0 <= j < input.len() implies #[trigger] log[j].task_id == j by {
            assert(executions[j].task_id() == j);
        }
    }
    let ghost state = ExecutionState {
        object_versions: store.versions(),
        executed_tasks: log_task_ids(log),
    };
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
