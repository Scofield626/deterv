#![verifier::deprecated_postcondition_mut_ref_style(true)]
//! Speculate concurrently, then validate and commit transactions in input order.
use crate::framework::permissions::{init_obj_invariant, ObjInvariant, Permit, PermitList};
use crate::framework::permissions::{permit_objs, permit_versions};
use crate::framework::spec::sequential::{
    lemma_sequential_execution_executed_tasks, log_task_ids, sequential_execution, ExecutionState,
    Transaction,
};
use crate::framework::spec::versions::{advance_head, head_version};
use crate::framework::store::{write_data_objs, CommitStore, ReadWrite, StoreHandle, StoreWitness};
use crate::framework::types::*;
use crate::verified_rt::pool::{LocalFuture, PoolHandle, TrustedPool};
mod phase;
mod speculation;
use phase::{commit_transaction, EpochPhase};
pub use speculation::ReadView;
use speculation::{speculate, Execution, Speculation};
use std::collections::HashSet;
use std::sync::Arc;
use vstd::prelude::*;
use vstd::std_specs::hash::*;
use vstd::tokens::InstanceId;

verus! {

broadcast use {group_hash_axioms, vstd::seq::group_seq_lemmas, vstd::seq_lib::group_seq_properties};

spec fn objects(keys: Set<u64>) -> ISet<ObjId> {
    ISet::new(|o: ObjId| keys.contains(o.id))
}

fn validate_reads(reads: &HashSet<u64>, accessed: &HashSet<u64>) -> (out: bool)
    ensures
        out == reads@.disjoint(accessed@),
{
    for key in iter: reads.iter()
        invariant
            iter.seq().unref().to_set() == reads@,
            forall|j: int| 0 <= j < iter.index() ==> !accessed@.contains(*#[trigger] iter.seq()[j]),
    {
        if accessed.contains(key) {
            return false;
        }
    }
    true
}

/// The coordinator retains each object's authority and current permit between commits.
/// Workers hold read tickets; they never receive these permits.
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

/// Successful jobs return the read ticket only after constructing execution evidence.
/// Inherits `prophetic` from `Speculation::from`, which checks the callback borrow's final read set.
#[verifier::prophetic]
spec fn completed_job<S: CommitStore, F: Fn(&mut ReadView<S>) -> (R, Vec<(ObjId, S::Value)>), R>(
    out: (F, Speculation<F, S::Value, R>, Tracked<EpochPhase::tickets>),
    task: F,
    epoch: InstanceId,
    task_id: nat,
    log_prefix_len: nat,
    store: StoreHandle<S, ReadWrite>,
) -> bool {
    &&& out.0 == task
    &&& out.1.from(task, epoch, task_id, log_prefix_len, store)
    &&& out.2@.instance_id() == epoch
    &&& out.2@.element() == (task_id, log_prefix_len)
}

/// Join all initial speculation before committing any transaction, including after worker errors.
/// Return speculative outputs in reverse order so the coordinator can pop them in input order.
fn speculate_epoch<
    S: CommitStore + 'static,
    R: Send + 'static,
    F: Fn(&mut ReadView<S>) -> (R, Vec<(ObjId, S::Value)>) + Send + 'static,
>(
    store: &Arc<StoreHandle<S, ReadWrite>>,
    pool: &TrustedPool,
    tasks: Vec<F>,
    Tracked(phase): Tracked<&EpochPhase::Instance>,
    Tracked(log_prefix_len): Tracked<&EpochPhase::log_prefix_len>,
    Tracked(readers): Tracked<&mut EpochPhase::readers>,
) -> (out: Result<Vec<(F, Speculation<F, S::Value, R>)>, String>) where S::Value: 'static
    requires
        log_prefix_len.instance_id() == phase.id(),
        log_prefix_len.value() == 0,
        old(readers).instance_id() == phase.id(),
        old(readers).value() == 0,
        forall|j: int, view: &mut ReadView<S>|
            0 <= j < tasks.len() && view.reads().is_empty() ==> #[trigger] tasks@[j].requires(
                (view,),
            ),
    ensures
        readers.instance_id() == phase.id(),
        out is Ok ==> readers.value() == 0,
        out is Ok ==> out->Ok_0.len() == tasks.len(),
        out is Ok ==> forall|j: int|
            #![trigger out->Ok_0@[j]]
            0 <= j < out->Ok_0.len() ==> {
                let index = tasks.len() - 1 - j;
                &&& out->Ok_0@[j].0 == tasks@[index]
                &&& out->Ok_0@[j].1.from(tasks@[index], phase.id(), index as nat, 0, **store)
            },
{
    let n = tasks.len();
    let ghost input = tasks@;
    let mut jobs: Vec<PoolHandle<(F, Speculation<F, S::Value, R>, Tracked<EpochPhase::tickets>)>> =
        Vec::new();
    for task in submit: tasks.into_iter()
        invariant
            jobs.len() == submit.index(),
            submit.seq() == input,
            n == input.len(),
            log_prefix_len.instance_id() == phase.id(),
            log_prefix_len.value() == 0,
            readers.instance_id() == phase.id(),
            readers.value() == jobs.len(),
            forall|j: int, view: &mut ReadView<S>|
                0 <= j < input.len() && view.reads().is_empty() ==> #[trigger] input[j].requires(
                    (view,),
                ),
            forall|j: int, out: (F, Speculation<F, S::Value, R>, Tracked<EpochPhase::tickets>)|
                0 <= j < jobs.len() && #[trigger] jobs@[j].predicate(out) ==> completed_job(
                    out,
                    input[j],
                    phase.id(),
                    j as nat,
                    0,
                    **store,
                ),
    {
        let ghost task_id = jobs.len() as nat;
        let tracked ticket = phase.start(task_id, log_prefix_len, readers);
        let shared = store.clone();
        let ghost epoch = phase.id();
        let ghost snapshot_store = store;
        let job = pool.submit(
            move || -> (future: LocalFuture<
                (F, Speculation<F, S::Value, R>, Tracked<EpochPhase::tickets>),
            >)
                ensures
                    forall|out: (F, Speculation<F, S::Value, R>, Tracked<EpochPhase::tickets>)|
                     #[trigger]
                        future.predicate(out) ==> completed_job(
                            out,
                            task,
                            epoch,
                            task_id,
                            0,
                            **snapshot_store,
                        ),
                { LocalFuture::new(speculate(shared, task, Tracked(ticket))) },
        );
        jobs.push(job);
    }

    let mut speculations: Vec<(F, Speculation<F, S::Value, R>)> = Vec::new();
    let mut failure = None;
    while jobs.len() > 0
        invariant
            n == input.len(),
            jobs.len() + speculations.len() <= n,
            log_prefix_len.instance_id() == phase.id(),
            log_prefix_len.value() == 0,
            readers.instance_id() == phase.id(),
            failure is None ==> readers.value() == jobs.len(),
            failure is None ==> jobs.len() + speculations.len() == n,
            forall|j: int, out: (F, Speculation<F, S::Value, R>, Tracked<EpochPhase::tickets>)|
                0 <= j < jobs.len() && #[trigger] jobs@[j].predicate(out) ==> completed_job(
                    out,
                    input[j],
                    phase.id(),
                    j as nat,
                    0,
                    **store,
                ),
            failure is None ==> forall|j: int|
                #![trigger speculations@[j]]
                0 <= j < speculations.len() ==> {
                    let index = n - 1 - j;
                    &&& speculations@[j].0 == input[index]
                    &&& speculations@[j].1.from(input[index], phase.id(), index as nat, 0, **store)
                },
        decreases jobs.len(),
    {
        let job = jobs.pop().unwrap();
        match job.join() {
            Ok((task, speculation, ticket)) => {
                let Tracked(ticket) = ticket;
                proof {
                    phase.finish(jobs.len() as nat, 0, log_prefix_len, readers, ticket);
                }
                speculations.push((task, speculation));
            },
            Err(error) => failure = Some(error),
        }
    }
    if let Some(error) = failure {
        return Err(error);
    }
    Ok(speculations)
}

/// The retry's ticket records the coordinator's current `log_prefix_len`.
fn retry_transaction<
    S: CommitStore + 'static,
    R: Send + 'static,
    F: Fn(&mut ReadView<S>) -> (R, Vec<(ObjId, S::Value)>) + Send + 'static,
>(
    store: &Arc<StoreHandle<S, ReadWrite>>,
    pool: &TrustedPool,
    task: F,
    Tracked(phase): Tracked<&EpochPhase::Instance>,
    Tracked(log_prefix_len): Tracked<&EpochPhase::log_prefix_len>,
    Tracked(readers): Tracked<&mut EpochPhase::readers>,
) -> (out: Result<(F, Speculation<F, S::Value, R>), String>) where S::Value: 'static
    requires
        log_prefix_len.instance_id() == phase.id(),
        old(readers).instance_id() == phase.id(),
        old(readers).value() == 0,
        forall|view: &mut ReadView<S>|
            view.reads().is_empty() ==> #[trigger] task.requires((view,)),
    ensures
        readers.instance_id() == phase.id(),
        out is Ok ==> readers.value() == 0,
        out is Ok ==> out->Ok_0.0 == task,
        out is Ok ==> out->Ok_0.1.from(
            task,
            phase.id(),
            log_prefix_len.value(),
            log_prefix_len.value(),
            **store,
        ),
{
    let ghost position = log_prefix_len.value();
    let tracked ticket = phase.start(position, log_prefix_len, readers);
    let shared = store.clone();
    let ghost epoch = phase.id();
    let ghost snapshot_store = store;
    let job = pool.submit(
        move || -> (future: LocalFuture<
            (F, Speculation<F, S::Value, R>, Tracked<EpochPhase::tickets>),
        >)
            ensures
                forall|out: (F, Speculation<F, S::Value, R>, Tracked<EpochPhase::tickets>)|
                 #[trigger]
                    future.predicate(out) ==> completed_job(
                        out,
                        task,
                        epoch,
                        position,
                        position,
                        **snapshot_store,
                    ),
            { LocalFuture::new(speculate(shared, task, Tracked(ticket))) },
    );
    match job.join() {
        Ok((task, speculation, ticket)) => {
            let Tracked(ticket) = ticket;
            proof {
                phase.finish(position, position, log_prefix_len, readers, ticket);
            }
            Ok((task, speculation))
        },
        Err(error) => Err(error),
    }
}

/// Successful epoch output, with private evidence for committed executions, applied writes, and final versions.
#[verifier::reject_recursive_types(S)]
pub struct EpochOutput<S: CommitStore, R, F> {
    pub store: Arc<StoreHandle<S, ReadWrite>>,
    pub results: Vec<R>,
    executions: Tracked<Seq<Execution<F, S::Value, R>>>,
    write_witnesses: Tracked<Seq<StoreWitness<S::Value>>>,
    log: Ghost<Seq<Transaction>>,
    state: Ghost<ExecutionState>,
}

/// Each committed execution read versions matching its application permits.
#[verifier::prophetic]
spec fn committed_executions<
    S: CommitStore,
    F: Fn(&mut ReadView<S>) -> (R, Vec<(ObjId, S::Value)>),
    R,
>(
    executions: Seq<Execution<F, S::Value, R>>,
    write_witnesses: Seq<StoreWitness<S::Value>>,
    tasks: Seq<F>,
    results: Seq<R>,
    log: Seq<Transaction>,
    store: StoreHandle<S, ReadWrite>,
) -> bool {
    &&& executions.len() == write_witnesses.len() == results.len() == log.len()
    &&& executions.len() <= tasks.len()
    &&& forall|j: int|
        0 <= j < executions.len() ==> {
            let e = #[trigger] executions[j];
            &&& e.invoked(store)
            &&& e.task() == tasks[j]
            &&& e.task_id() == j
            &&& write_witnesses[j].matches(store.id(), j as u64, e.writes())
            &&& write_witnesses[j].input_permits().objs() == log[j].access_set
            &&& e.result() == results[j]
            &&& log[j].task_id == j
            &&& log[j].access_set == objects(e.reads()).union(write_data_objs(e.writes()))
            &&& e.reads_match_permits(log.take(j), write_witnesses[j].input_permits())
        }
}

impl<S: CommitStore, R, F: Fn(&mut ReadView<S>) -> (R, Vec<(ObjId, S::Value)>)> EpochOutput<
    S,
    R,
    F,
> {
    pub closed spec fn result_values(&self) -> Seq<R> {
        self.results@
    }

    pub closed spec fn log(&self) -> Seq<Transaction> {
        self.log@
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
            *self.store,
        )
    }
}

/// Speculate one epoch, then validate and commit transactions in input order.
/// Each callback starts with an empty read set, including on retry.
/// Task determinism, no bypass access, and faithful storage remain application assumptions.
pub fn run_epoch<
    S: CommitStore + 'static,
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
{
    let store = Arc::new(StoreHandle::new(store));
    let n = tasks.len();
    let ghost input = tasks@;
    let tracked (phase, mut log_prefix_len, mut readers, tickets) = EpochPhase::Instance::new();
    let mut speculations = match speculate_epoch(
        &store,
        pool,
        tasks,
        Tracked(&phase),
        Tracked(&log_prefix_len),
        Tracked(&mut readers),
    ) {
        Ok(speculations) => speculations,
        Err(error) => return Err(error),
    };

    // Every committed access advances a permit, including a read-only access.
    let mut accessed: HashSet<u64> = HashSet::new();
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
            log_prefix_len.instance_id() == phase.id(),
            log_prefix_len.value() == i,
            readers.instance_id() == phase.id(),
            readers.value() == 0,
            forall|j: int|
                #![trigger speculations@[j]]
                0 <= j < speculations.len() ==> {
                    let index = n - 1 - j;
                    &&& speculations@[j].0 == input[index]
                    &&& speculations@[j].1.from(input[index], phase.id(), index as nat, 0, *store)
                },
            authorities.wf(i as nat),
            objects(accessed@) == authorities.versions().dom(),
            committed_executions(executions, write_witnesses, input, results@, log, *store),
            log.len() == i,
            authorities.versions() == sequential_execution(log).object_versions,
        decreases n - i,
    {
        let (task, mut speculation) = speculations.pop().unwrap();
        assert(task == input[i as int]);
        if !validate_reads(&speculation.reads, &accessed) {
            speculation =
            match retry_transaction(
                &store,
                pool,
                task,
                Tracked(&phase),
                Tracked(&log_prefix_len),
                Tracked(&mut readers),
            ) {
                Ok((retried, replacement)) => {
                    assert(retried == input[i as int]);
                    replacement
                },
                Err(error) => return Err(error),
            };
        }
        assert(speculation.wf());
        assert(speculation.execution@.log_prefix_len() == i || speculation.reads@.disjoint(
            accessed@,
        ));
        assert(speculation.execution@.log_prefix_len() == i || objects(
            speculation.execution@.reads(),
        ).disjoint(objects(accessed@)));
        let ghost validated_execution = speculation.execution@;

        // Collect one permit per read or written object after selecting the invocation.
        let ghost read_objects = speculation.reads@;
        let mut access = speculation.reads;
        for write in iter: speculation.writes.iter()
            invariant
                read_objects.subset_of(access@),
                objects(access@).subset_of(
                    objects(read_objects).union(write_data_objs(speculation.writes@)),
                ),
                forall|j: int|
                    0 <= j < iter.index() ==> access@.contains(
                        #[trigger] speculation.writes@[j].0.id,
                    ),
        {
            access.insert(write.0.id);
        }

        assert(objects(access@) =~= objects(read_objects).union(
            write_data_objs(speculation.writes@),
        ));
        let ghost prior_versions = authorities.versions();
        let len = access.len();
        // Take permits for transaction i only after validation or retry determines its accesses.
        let tracked (invariants, permits) = authorities.take(access@, i as nat);
        let txn_permits = PermitList { len, permits: Tracked(permits) };
        // Initial reads retain INITIAL_VERSION; a retry reads the current prefix.
        assert(validated_execution.reads_match_permits(log, txn_permits));
        assert(readers.value() == 0);
        let committed = commit_transaction(
            &store,
            i as u64,
            &speculation.writes,
            Tracked(&invariants),
            txn_permits,
            Tracked(&phase),
            Tracked(&mut log_prefix_len),
            Tracked(&readers),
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
            // Appending a commit preserves every earlier invocation's observed prefix.
            assert forall|j: int| 0 <= j <= i implies #[trigger] log.take(j) == previous_log.take(
                j,
            ) by {
                assert(log.take(j) =~= previous_log.take(j));
            }
            assert(authorities.versions() == sequential_execution(log).object_versions);
            write_witnesses.tracked_push(witness);
            executions.tracked_push(speculation.execution.get());
        }
        // Record all accesses so later initial speculations detect version advances.
        let ghost prior_accessed = accessed@;
        for key in iter: access.iter()
            invariant
                iter.seq().unref().to_set() == access@,
                prior_accessed.subset_of(accessed@),
                accessed@.subset_of(prior_accessed.union(access@)),
                forall|j: int|
                    0 <= j < iter.index() ==> accessed@.contains(#[trigger] *iter.seq()[j]),
        {
            accessed.insert(*key);
        }
        assert(accessed@ =~= prior_accessed.union(access@));
        results.push(speculation.result);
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
            write_witnesses: Tracked(write_witnesses),
            log: Ghost(log),
            state: Ghost(state),
        },
    )
}

} // verus!
