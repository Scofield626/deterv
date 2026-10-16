#![verifier::deprecated_postcondition_mut_ref_style(true)]
//! Speculate concurrently, then validate and commit transactions in input order.
use crate::framework::commit::commit_effects_ghost;
use crate::framework::permissions::{init_obj_invariant, ObjInvariant, Permit, PermitList};
use crate::framework::permissions::{permit_objs, permit_versions};
use crate::framework::spec::sequential::{
    lemma_sequential_execution_executed_tasks, log_task_ids, sequential_execution, ExecutionState,
    Transaction,
};
use crate::framework::spec::versions::{advance_head, head_version};
use crate::framework::store::{write_data_objs, StoreHandle, Versioned, VersionedCommitStore};
use crate::framework::types::*;
use crate::framework::versioned_store::apply_writes;
use crate::verified_rt::pool::{LocalFuture, PoolHandle, TrustedPool};
mod speculation;
mod validation;
pub use speculation::ReadView;
use speculation::{speculate, Execution, Speculation};
use std::collections::HashSet;
use std::sync::Arc;
use validation::{read_objects, reads_match, validate_reads};
use vstd::prelude::*;
use vstd::std_specs::hash::*;

verus! {

broadcast use {group_hash_axioms, vstd::seq::group_seq_lemmas, vstd::seq_lib::group_seq_properties};

spec fn objects(keys: Set<u64>) -> ISet<ObjId> {
    ISet::new(|o: ObjId| keys.contains(o.id))
}

/// The coordinator retains each object's authority and current permit between commits.
/// Workers record versions; they never receive these permits.
/// Discarded speculations create or advance no object permits.
tracked struct AuthoritiesAndPermits {
    entries: IMap<ObjId, (Arc<ObjInvariant>, Permit)>,
}

impl AuthoritiesAndPermits {
    spec fn versions(self) -> IMap<ObjId, SeqNum> {
        IMap::new(|o: ObjId| self.entries.contains_key(o), |o: ObjId| self.entries[o].1.version())
    }

    // Each committed transaction advances an object at most once, including read-only accesses.
    spec fn wf(self, committed_count: nat) -> bool {
        forall|o: ObjId| #[trigger]
            self.entries.contains_key(o) ==> {
                let (inv, p) = self.entries[o];
                &&& p.wf() && p.obj == o
                &&& inv.constant() == (o, p.auth_id)
                &&& p.version().value <= INITIAL_VERSION + committed_count
            }
    }

    /// Retain the same object authorities and their advanced permits for later transactions.
    proof fn put_back(
        tracked &mut self,
        tracked invariants: Seq<Arc<ObjInvariant>>,
        tracked permits: Seq<Permit>,
        committed_count: nat,
    )
        requires
            old(self).wf(committed_count),
            crate::framework::commit::permit_seq_matches_invariants(invariants, permits),
            forall|j: int|
                0 <= j < permits.len() ==> #[trigger] permits[j].wf() && permits[j].version().value
                    <= INITIAL_VERSION + committed_count,
        ensures
            self.wf(committed_count),
            self.versions() == old(self).versions().union_prefer_right(permit_versions(permits)),
        decreases permits.len(),
    {
        let ghost before = self.versions();
        let ghost original = permits;
        let tracked mut invariants = invariants;
        let tracked mut permits = permits;
        if permits.len() > 0 {
            let tracked p = permits.tracked_pop();
            let tracked inv = invariants.tracked_pop();
            assert(p.wf() && p.obj == inv.constant().0 && p.auth_id == inv.constant().1);
            assert(p.version().value <= INITIAL_VERSION + committed_count);
            assert(original.take(original.len() - 1) == permits);
            assert(permit_versions(original) == permit_versions(permits).insert(
                p.obj,
                p.version(),
            ));
            self.put_back(invariants, permits, committed_count);
            let ghost rest = self.versions();
            self.entries.tracked_insert(p.obj, (inv, p));
            assert(self.versions() =~= rest.insert(p.obj, p.version()));
        }
        assert(self.versions() =~= before.union_prefer_right(permit_versions(original)));
    }

    /// Collect permits for a validated speculation's read keys and write set keys.
    /// Reuse existing authorities; initialize unseen objects at `INITIAL_VERSION` within this epoch.
    /// Permits identify objects, authorities, and versions, not transactions.
    /// `committed_count` bounds version progress; the coordinator supplies transaction ordering.
    proof fn take(tracked &mut self, objects: Set<u64>, committed_count: nat) -> (tracked out: (
        Seq<Arc<ObjInvariant>>,
        Seq<Permit>,
    ))
        requires
            old(self).wf(committed_count),
            objects.len() <= usize::MAX,
            INITIAL_VERSION + committed_count < MAX_VERSION,
        ensures
            self.wf(committed_count),
            self.entries == old(self).entries.restrict(
                ISet::new(|o: ObjId| !objects.contains(o.id)),
            ),
            out.1.len() == objects.len(),
            permit_versions(out.1) == IMap::new(
                |o: ObjId| objects.contains(o.id),
                |o: ObjId| head_version(old(self).versions(), o),
            ),
            (PermitList { len: out.1.len() as usize, permits: Tracked(out.1) }).wf(),
            forall|j: int|
                0 <= j < out.1.len() ==> #[trigger] out.1[j].version().value <= INITIAL_VERSION
                    + committed_count,
            crate::framework::commit::permit_seq_matches_invariants(out.0, out.1),
            permit_objs(out.1) == ISet::new(|o: ObjId| objects.contains(o.id)),
        decreases objects.len(),
    {
        let ghost prior = self.versions();
        if objects.is_empty() {
            (Seq::tracked_empty(), Seq::tracked_empty())
        } else {
            // Reuse this object's authority, or create its initial authority on first access.
            let key = objects.choose();
            let obj = ObjId { id: key };
            let tracked (inv, permit) = if self.entries.contains_key(obj) {
                self.entries.tracked_remove(obj)
            } else {
                let tracked (inv, permit) = init_obj_invariant(
                    obj,
                    SeqNum { value: INITIAL_VERSION },
                    0,
                );
                (Arc::new(inv), permit)
            };
            // Collect the remaining objects, then append this object's permit and matching handle.
            let tracked (mut invariants, mut permits) = self.take(
                objects.remove(key),
                committed_count,
            );
            let ghost before = permits;
            permits.tracked_push(permit);
            assert(permits.take(permits.len() - 1) == before);
            assert(permit_versions(permits) == permit_versions(before).insert(
                permit.obj,
                permit.version(),
            ));
            // Show that the returned permits cover exactly the requested objects.
            assert forall|o: ObjId| #[trigger]
                permit_objs(permits).contains(o) == objects.contains(o.id) by {
                if o == obj {
                    assert(permits[before.len() as int].obj == o);
                } else if objects.contains(o.id) {
                    assert(permit_objs(before).contains(o));
                    let j = choose|j: int| 0 <= j < before.len() && #[trigger] before[j].obj == o;
                    assert(permits[j].obj == o);
                } else if permit_objs(permits).contains(o) {
                    let j = choose|j: int| 0 <= j < permits.len() && #[trigger] permits[j].obj == o;
                    if j < before.len() {
                        assert(permit_objs(before).contains(o));
                    }
                }
            }
            assert(permit_objs(permits) =~= ISet::new(|o: ObjId| objects.contains(o.id)));
            // Show that the appended object is unique and preserves the previous versions.
            assert forall|j: int| 0 <= j < before.len() implies #[trigger] before[j].obj != obj by {
                assert(permit_objs(before).contains(before[j].obj));
            }
            invariants.tracked_push(inv);
            assert(permit_versions(permits) =~= IMap::new(
                |o: ObjId| objects.contains(o.id),
                |o: ObjId| head_version(prior, o),
            ));
            (invariants, permits)
        }
    }
}

/// Join every initial speculation before committing, even when a worker fails.
/// Return outputs in reverse order so the coordinator can pop them in input order.
fn speculate_epoch<
    S: VersionedCommitStore + 'static,
    R: Send + 'static,
    F: Fn(&mut ReadView<S>) -> (R, Vec<(ObjId, S::Value)>) + Send + 'static,
>(store: &Arc<StoreHandle<S, Versioned>>, pool: &TrustedPool, tasks: Vec<F>) -> (out: Result<
    Vec<(F, Speculation<F, S::Value, R>)>,
    String,
>) where S::Value: 'static
    requires
        forall|j: int, view: &mut ReadView<S>|
            0 <= j < tasks.len() && view.reads().is_empty() ==> #[trigger] tasks@[j].requires(
                (view,),
            ),
    ensures
        out is Ok ==> out->Ok_0.len() == tasks.len(),
        out is Ok ==> forall|j: int|
            #![trigger out->Ok_0@[j]]
            0 <= j < out->Ok_0.len() ==> {
                let index = tasks.len() - 1 - j;
                &&& out->Ok_0@[j].0 == tasks@[index]
                &&& out->Ok_0@[j].1.from::<S>(tasks@[index], index as nat)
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
            forall|j: int, view: &mut ReadView<S>|
                0 <= j < input.len() && view.reads().is_empty() ==> #[trigger] input[j].requires(
                    (view,),
                ),
            forall|j: int, out: (F, Speculation<F, S::Value, R>)|
                0 <= j < jobs.len() && #[trigger] jobs@[j].predicate(out) ==> out.0 == input[j]
                    && out.1.from::<S>(input[j], j as nat),
    {
        jobs.push(submit_speculation(store, pool, task, Ghost(jobs.len() as nat)));
    }
    let mut speculations: Vec<(F, Speculation<F, S::Value, R>)> = Vec::new();
    let mut failure = None;
    while jobs.len() > 0
        invariant
            n == input.len(),
            jobs.len() + speculations.len() <= n,
            failure is None ==> jobs.len() + speculations.len() == n,
            forall|j: int, out: (F, Speculation<F, S::Value, R>)|
                0 <= j < jobs.len() && #[trigger] jobs@[j].predicate(out) ==> out.0 == input[j]
                    && out.1.from::<S>(input[j], j as nat),
            failure is None ==> forall|j: int|
                #![trigger speculations@[j]]
                0 <= j < speculations.len() ==> {
                    let index = n - 1 - j;
                    &&& speculations@[j].0 == input[index]
                    &&& speculations@[j].1.from::<S>(input[index], index as nat)
                },
        decreases jobs.len(),
    {
        let job = jobs.pop().unwrap();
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
    F: Fn(&mut ReadView<S>) -> (R, Vec<(ObjId, S::Value)>) + Send + 'static,
>(
    store: &Arc<StoreHandle<S, Versioned>>,
    pool: &TrustedPool,
    task: F,
    Ghost(task_id): Ghost<nat>,
) -> (job: PoolHandle<(F, Speculation<F, S::Value, R>)>) where S::Value: 'static
    requires
        forall|view: &mut ReadView<S>|
            view.reads().is_empty() ==> #[trigger] task.requires((view,)),
    ensures
        forall|out: (F, Speculation<F, S::Value, R>)| #[trigger]
            job.predicate(out) ==> out.0 == task && out.1.from::<S>(task, task_id),
{
    let shared = store.clone();
    pool.submit(
        move || -> (future: LocalFuture<(F, Speculation<F, S::Value, R>)>)
            ensures
                forall|out: (F, Speculation<F, S::Value, R>)| #[trigger]
                    future.predicate(out) ==> out.0 == task && out.1.from::<S>(task, task_id),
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

/// Each committed execution read the versions left by the preceding log prefix.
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
            &&& log[j].access_set == read_objects(e.reads()).union(write_data_objs(e.writes()))
            &&& reads_match(e.reads(), sequential_execution(log.take(j)).object_versions)
        }
}

impl<
    S: VersionedCommitStore,
    R,
    F: Fn(&mut ReadView<S>) -> (R, Vec<(ObjId, S::Value)>),
> EpochOutput<S, R, F> {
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
    #[verifier::prophetic]
    pub closed spec fn completed(&self, tasks: Seq<F>, initial: IMap<ObjId, S::Value>) -> bool {
        &&& self.results.len() == tasks.len()
        &&& committed_executions::<S, F, R>(self.executions@, tasks, self.results@, self.log@)
        &&& self.store.values() == apply_executions(initial, self.executions@)
    }
}

/// Speculate one epoch, then validate and commit transactions in input order.
/// Each callback starts with an empty read set, including on retry.
/// Task determinism and no bypass access remain application assumptions.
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
            0 <= j < tasks.len() && view.reads().is_empty() ==> #[trigger] tasks@[j].requires(
                (view,),
            ),
    ensures
        out is Ok ==> out->Ok_0.completed(tasks@, store.values()),
        out is Ok ==> out->Ok_0.result_values().len() == tasks.len(),
        out is Ok ==> out->Ok_0.log().len() == tasks.len(),
        out is Ok ==> forall|j: int|
            0 <= j < tasks.len() ==> #[trigger] out->Ok_0.log()[j].task_id == j,
        out is Ok ==> out->Ok_0.final_state() == sequential_execution(out->Ok_0.log()),
        out is Ok ==> out->Ok_0.storage_versions() == out->Ok_0.final_state().object_versions,
{
    let ghost initial_values = store.values();
    let n = tasks.len();
    let ghost input = tasks@;
    let store = Arc::new(store);
    let mut speculations = match speculate_epoch(&store, pool, tasks) {
        Ok(speculations) => speculations,
        Err(error) => return Err(error),
    };

    let mut store = match reclaim_store(store) {
        Ok(store) => store,
        Err(error) => return Err(error),
    };
    let mut results = Vec::new();
    let ghost mut log: Seq<Transaction> = Seq::empty();
    let tracked mut executions: Seq<Execution<F, S::Value, R>> = Seq::tracked_empty();
    let tracked mut authorities = AuthoritiesAndPermits { entries: IMap::tracked_empty() };
    let mut i = 0;
    while i < n
        invariant
            i <= n,
            n == input.len(),
            n < MAX_VERSION - INITIAL_VERSION,
            results.len() == i,
            speculations.len() == n - i,
            forall|j: int, view: &mut ReadView<S>|
                0 <= j < input.len() && view.reads().is_empty() ==> #[trigger] input[j].requires(
                    (view,),
                ),
            forall|j: int|
                #![trigger speculations@[j]]
                0 <= j < speculations.len() ==> {
                    let index = n - 1 - j;
                    &&& speculations@[j].0 == input[index]
                    &&& speculations@[j].1.from::<S>(input[index], index as nat)
                },
            authorities.wf(i as nat),
            store.versions() == authorities.versions(),
            store.values() == apply_executions(initial_values, executions),
            committed_executions::<S, F, R>(executions, input, results@, log),
            log.len() == i,
            authorities.versions() == sequential_execution(log).object_versions,
        decreases n - i,
    {
        let (task, mut speculation) = speculations.pop().unwrap();
        if !validate_reads(&store, &speculation.reads) {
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
            assert(speculation.from::<S>(input[i as int], i as nat));
            // Validate retries too; no invocation may commit mismatched observations.
            if !validate_reads(&store, &speculation.reads) {
                return Err("read version changed during retry".to_string());
            }
        }
        let Speculation { reads, writes, result, execution } = speculation;
        let ghost prior_versions = authorities.versions();
        let ghost prior_values = store.values();
        let ghost read_set = read_objects(reads@);
        let ghost write_seq = writes@;

        // Advance each accessed object once, then apply writes in order.
        let mut access: HashSet<u64> = HashSet::new();
        for read in iter: reads.iter()
            invariant
                i < MAX_VERSION - INITIAL_VERSION,
                authorities.wf(i as nat),
                authorities.versions() == prior_versions,
                store.values() == prior_values,
                store.versions() == advance_head(prior_versions, objects(access@)),
                read_set == read_objects(reads@),
                objects(access@).subset_of(read_set),
                forall|j: int|
                    0 <= j < iter.index() ==> access@.contains(#[trigger] reads@[j].0.id),
        {
            if access.insert(read.0.id) {
                store.advance(read.0);
            }
        }
        for write in iter: writes.into_iter()
            invariant
                iter.seq() == write_seq,
                i < MAX_VERSION - INITIAL_VERSION,
                authorities.wf(i as nat),
                authorities.versions() == prior_versions,
                store.values() == apply_writes(prior_values, write_seq.take(iter.index() as int)),
                store.versions() == advance_head(prior_versions, objects(access@)),
                read_set.subset_of(objects(access@)),
                objects(access@).subset_of(read_set.union(write_data_objs(write_seq))),
                forall|j: int|
                    0 <= j < iter.index() ==> access@.contains(#[trigger] write_seq[j].0.id),
        {
            let ghost k = iter.index() as int;
            let (object, value) = write;
            if access.insert(object.id) {
                store.advance(object);
            }
            store.write(object, value);
            assert(write_seq.take(k + 1).drop_last() =~= write_seq.take(k));
        }
        assert(objects(access@) =~= read_set.union(write_data_objs(write_seq)));

        // Take permits for transaction i only after validation or retry determines its accesses.
        let len = access.len();
        let tracked (invariants, permits) = authorities.take(access@, i as nat);
        let advanced = commit_effects_ghost(
            Tracked(&invariants),
            PermitList { len, permits: Tracked(permits) },
        );
        proof {
            authorities.put_back(invariants, advanced.permits.get(), (i + 1) as nat);
            let ghost previous_log = log;
            let ghost previous_executions = executions;
            log = log.push(Transaction { task_id: i as u64, access_set: objects(access@) });
            executions.tracked_push(execution.get());
            assert(executions.drop_last() == previous_executions);
            assert forall|j: int| 0 <= j <= i implies #[trigger] log.take(j) == previous_log.take(
                j,
            ) by {}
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
        object_versions: authorities.versions(),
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
