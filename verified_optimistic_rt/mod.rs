#![verifier::deprecated_postcondition_mut_ref_style(true)]
//! Speculate concurrently, then validate and commit transactions in input order.
use crate::framework::permissions::{init_obj_invariant, ObjInvariant, Permit, PermitList};
use crate::framework::permissions::{permit_objs, permit_versions};
use crate::framework::spec::sequential::{
    lemma_sequential_execution_executed_tasks, log_task_ids, sequential_execution, ExecutionState,
    Transaction,
};
use crate::framework::spec::versions::{advance_head, head_version};
use crate::framework::store::{
    write_data_objs, StoreHandle, StoreWitness, Versioned, VersionedCommitStore,
};
use crate::framework::types::*;
use crate::verified_rt::pool::{LocalFuture, PoolHandle, TrustedPool};
mod speculation;
mod validation;
use crate::framework::commit::commit_versioned_effects;
pub use speculation::ReadView;
use speculation::{speculate, Execution, Speculation};
use std::collections::HashSet;
use std::sync::Arc;
use validation::{read_objects, validate_reads};
use vstd::prelude::*;
use vstd::resource::Loc;
use vstd::std_specs::hash::*;

verus! {

broadcast use {group_hash_axioms, vstd::seq::group_seq_lemmas, vstd::seq_lib::group_seq_properties};

spec fn objects(keys: Set<u64>) -> ISet<ObjId> {
    ISet::new(|o: ObjId| keys.contains(o.id))
}

/// Keep the lookup set and the distinct object list passed to storage in agreement.
fn insert_access(keys: &mut HashSet<u64>, access: &mut Vec<ObjId>, object: ObjId)
    requires
        old(access)@.no_duplicates(),
        old(access)@.to_set().to_iset() == objects(old(keys)@),
    ensures
        keys@ == old(keys)@.insert(object.id),
        access@.no_duplicates(),
        access@.to_set().to_iset() == objects(keys@),
{
    broadcast use {Seq::to_set_ensures, Seq::lemma_push_to_set_commute};

    let ghost before = access@;
    let ghost prior_keys = keys@;
    assert(access@.to_set().contains(object) == keys@.contains(object.id));
    if !keys.contains(&object.id) {
        assert(!access@.contains(object));
        access.push(object);
    }
    keys.insert(object.id);
    assert(access@.to_set() =~= before.to_set().insert(object));
    assert(objects(keys@) =~= objects(prior_keys).insert(object));
    assert(access@.to_set().to_iset() =~= objects(keys@));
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

/// Join all initial speculation, including after worker errors.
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
                &&& out->Ok_0@[j].1.from::<S>(tasks@[index], index as nat, store.id())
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
                    && out.1.from::<S>(input[j], j as nat, store.id()),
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
                    && out.1.from::<S>(input[j], j as nat, store.id()),
            failure is None ==> forall|j: int|
                #![trigger speculations@[j]]
                0 <= j < speculations.len() ==> {
                    let index = n - 1 - j;
                    &&& speculations@[j].0 == input[index]
                    &&& speculations@[j].1.from::<S>(input[index], index as nat, store.id())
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
            job.predicate(out) ==> out.0 == task && out.1.from::<S>(task, task_id, store.id()),
{
    let shared = store.clone();
    let ghost handle = store;
    pool.submit(
        move || -> (future: LocalFuture<(F, Speculation<F, S::Value, R>)>)
            ensures
                forall|out: (F, Speculation<F, S::Value, R>)| #[trigger]
                    future.predicate(out) ==> out.0 == task && out.1.from::<S>(
                        task,
                        task_id,
                        handle.id(),
                    ),
            { LocalFuture::new(speculate(shared, task, Ghost(task_id))) },
    )
}

/// Recover exclusive ownership after all worker handles have joined.
/// The pinned vstd lacks a specification for `Arc::try_unwrap`.
#[verifier::external_body]
fn reclaim_store<S: VersionedCommitStore>(shared: Arc<StoreHandle<S, Versioned>>) -> (out: Result<
    StoreHandle<S, Versioned>,
    String,
>)
    ensures
        out is Ok ==> out->Ok_0 == *shared,
{
    Arc::try_unwrap(shared).map_err(|_| "storage still shared after joining workers".to_string())
}

/// Successful epoch output, with private evidence for committed executions, applied writes, and final versions.
#[verifier::reject_recursive_types(S)]
pub struct EpochOutput<S: VersionedCommitStore, R, F> {
    pub store: Arc<StoreHandle<S, Versioned>>,
    pub results: Vec<R>,
    executions: Tracked<Seq<Execution<F, S::Value, R>>>,
    write_witnesses: Tracked<Seq<StoreWitness<S::Value>>>,
    log: Ghost<Seq<Transaction>>,
    state: Ghost<ExecutionState>,
}

/// Each committed execution read versions matching its application permits.
#[verifier::prophetic]
spec fn committed_executions<
    S: VersionedCommitStore,
    F: Fn(&mut ReadView<S>) -> (R, Vec<(ObjId, S::Value)>),
    R,
>(
    executions: Seq<Execution<F, S::Value, R>>,
    write_witnesses: Seq<StoreWitness<S::Value>>,
    tasks: Seq<F>,
    results: Seq<R>,
    log: Seq<Transaction>,
    store_id: Loc,
) -> bool {
    &&& executions.len() == write_witnesses.len() == results.len() == log.len()
    &&& executions.len() <= tasks.len()
    &&& forall|j: int|
        0 <= j < executions.len() ==> {
            let e = #[trigger] executions[j];
            &&& e.invoked::<S>(store_id)
            &&& e.task() == tasks[j]
            &&& e.task_id() == j
            &&& write_witnesses[j].matches(store_id, j as u64, e.writes())
            &&& write_witnesses[j].input_permits().objs() == log[j].access_set
            &&& e.result() == results[j]
            &&& log[j].task_id == j
            &&& log[j].access_set == read_objects(e.reads()).union(write_data_objs(e.writes()))
            &&& e.reads_match_permits(write_witnesses[j].input_permits())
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

    /// Every input task has one committed execution, its corresponding result, and evidence that its writes were applied.
    #[verifier::prophetic]
    pub closed spec fn completed(&self, tasks: Seq<F>) -> bool {
        &&& self.results.len() == tasks.len()
        &&& committed_executions(
            self.executions@,
            self.write_witnesses@,
            tasks,
            self.results@,
            self.log@,
            self.store.id(),
        )
    }
}

/// Speculate one epoch, then validate and commit transactions in input order.
/// Each callback starts with an empty read set, including on retry.
/// Task determinism, no bypass access, and faithful storage remain application assumptions.
pub fn run_epoch<
    S: VersionedCommitStore + 'static,
    R: Send + 'static,
    F: Fn(&mut ReadView<S>) -> (R, Vec<(ObjId, S::Value)>) + Send + 'static,
>(store: S, pool: &TrustedPool, tasks: Vec<F>) -> (out: Result<EpochOutput<S, R, F>, String>) where
    S::Value: 'static,

    requires
        tasks.len() < MAX_VERSION - INITIAL_VERSION,
        forall|j: int, view: &mut ReadView<S>|
            0 <= j < tasks.len() && view.reads().is_empty() ==> #[trigger] tasks@[j].requires(
                (view,),
            ),
    ensures
        out is Ok ==> out->Ok_0.completed(tasks@),
        out is Ok ==> out->Ok_0.result_values().len() == tasks.len(),
        out is Ok ==> out->Ok_0.log().len() == tasks.len(),
        out is Ok ==> forall|j: int|
            0 <= j < tasks.len() ==> #[trigger] out->Ok_0.log()[j].task_id == j,
        out is Ok ==> out->Ok_0.final_state() == sequential_execution(out->Ok_0.log()),
        out is Ok ==> out->Ok_0.storage_versions() == out->Ok_0.final_state().object_versions,
{
    let (store, Tracked(mut versions)) = StoreHandle::new_versioned(store);
    let store = Arc::new(store);
    let ghost store_id = store.id();
    let n = tasks.len();
    let ghost input = tasks@;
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
    let tracked mut write_witnesses = Seq::<StoreWitness<S::Value>>::tracked_empty();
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
                    &&& speculations@[j].1.from::<S>(input[index], index as nat, store.id())
                },
            authorities.wf(i as nat),
            versions.store_id() == store.id(),
            versions@ == authorities.versions(),
            versions@ == store.versions(),
            store.id() == store_id,
            committed_executions(executions, write_witnesses, input, results@, log, store.id()),
            log.len() == i,
            authorities.versions() == sequential_execution(log).object_versions,
        decreases n - i,
    {
        let (task, mut speculation) = speculations.pop().unwrap();
        assert(task == input[i as int]);
        if !validate_reads(&store, &speculation.reads, Tracked(&versions)) {
            let shared = Arc::new(store);
            let retried = submit_speculation(&shared, pool, task, Ghost(i as nat)).join();
            store =
            match reclaim_store(shared) {
                Ok(store) => store,
                Err(error) => return Err(error),
            };
            speculation =
            match retried {
                Ok((retried, replacement)) => {
                    assert(retried == input[i as int]);
                    replacement
                },
                Err(error) => return Err(error),
            };
            assert(speculation.from::<S>(input[i as int], i as nat, store.id()));
            // Validate retries too; no invocation may commit mismatched observations.
            if !validate_reads(&store, &speculation.reads, Tracked(&versions)) {
                return Err("read version changed during retry".to_string());
            }
        }
        assert(speculation.from::<S>(input[i as int], i as nat, store.id()));
        let ghost validated_execution = speculation.execution@;
        let ghost read_objects = read_objects(speculation.reads@);
        let mut access: HashSet<u64> = HashSet::new();
        let mut access_objects: Vec<ObjId> = Vec::new();
        for read in iter: speculation.reads.iter()
            invariant
                access_objects@.no_duplicates(),
                access_objects@.to_set().to_iset() == objects(access@),
                read_objects == validation::read_objects(speculation.reads@),
                objects(access@).subset_of(read_objects),
                forall|j: int|
                    0 <= j < iter.index() ==> access@.contains(
                        #[trigger] speculation.reads@[j].object().id,
                    ),
        {
            assert(read_objects.contains(read.object()));
            insert_access(&mut access, &mut access_objects, read.key());
        }
        assert(objects(access@) =~= read_objects);
        for write in iter: speculation.writes.iter()
            invariant
                access_objects@.no_duplicates(),
                access_objects@.to_set().to_iset() == objects(access@),
                read_objects.subset_of(objects(access@)),
                objects(access@).subset_of(
                    read_objects.union(write_data_objs(speculation.writes@)),
                ),
                forall|j: int|
                    0 <= j < iter.index() ==> access@.contains(
                        #[trigger] speculation.writes@[j].0.id,
                    ),
        {
            insert_access(&mut access, &mut access_objects, write.0);
        }

        assert(objects(access@) =~= read_objects.union(write_data_objs(speculation.writes@)));
        let ghost prior_versions = authorities.versions();
        let len = access.len();
        // Take permits for transaction i only after validation or retry determines its accesses.
        let tracked (invariants, permits) = authorities.take(access@, i as nat);
        let txn_permits = PermitList { len, permits: Tracked(permits) };
        assert(validated_execution.reads_match_permits(txn_permits));
        assert(txn_permits.versions() =~= IMap::new(
            |obj: ObjId| txn_permits.objs().contains(obj),
            |obj: ObjId| head_version(versions@, obj),
        ));
        let committed = commit_versioned_effects(
            &mut store,
            i as u64,
            &speculation.writes,
            &access_objects,
            Tracked(&invariants),
            txn_permits,
            Tracked(&mut versions),
        );
        let (advanced, Tracked(witness)) = committed.release(
            Ghost(store.id()),
            Ghost(i as u64),
            Ghost(speculation.writes@),
        );
        proof {
            authorities.put_back(invariants, advanced.permits.get(), (i + 1) as nat);
            assert(authorities.versions() =~= advance_head(prior_versions, objects(access@)));
            let ghost previous_log = log;
            log = log.push(Transaction { task_id: i as u64, access_set: objects(access@) });
            assert(log.drop_last() == previous_log);
            assert(authorities.versions() == sequential_execution(log).object_versions);
            write_witnesses.tracked_push(witness);
            executions.tracked_push(speculation.execution.get());
        }
        results.push(speculation.result);
        assert(executions[i as int] == validated_execution);
        assert(write_witnesses[i as int].input_permits() == txn_permits);
        assert(log[i as int].access_set == validation::read_objects(
            validated_execution.reads(),
        ).union(write_data_objs(validated_execution.writes())));
        assert(validated_execution.reads_match_permits(write_witnesses[i as int].input_permits()));
        assert(committed_executions(executions, write_witnesses, input, results@, log, store.id()))
            by {
            assert forall|j: int| 0 <= j < executions.len() implies {
                let e = #[trigger] executions[j];
                &&& e.invoked::<S>(store.id())
                &&& e.task() == input[j]
                &&& e.task_id() == j
                &&& write_witnesses[j].matches(store_id, j as u64, e.writes())
                &&& write_witnesses[j].input_permits().objs() == log[j].access_set
                &&& e.result() == results@[j]
                &&& log[j].task_id == j
                &&& log[j].access_set == validation::read_objects(e.reads()).union(
                    write_data_objs(e.writes()),
                )
                &&& e.reads_match_permits(write_witnesses[j].input_permits())
            } by {
                if j == i {
                    assert(executions[j] == validated_execution);
                }
            }
        }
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
            store: Arc::new(store),
            results,
            executions: Tracked(executions),
            write_witnesses: Tracked(write_witnesses),
            log: Ghost(log),
            state: Ghost(state),
        },
    )
}

} // verus!
