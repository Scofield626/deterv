#![verifier::deprecated_postcondition_mut_ref_style(true)]
//! Epoch speculation with ordered acceptance through the shared commit boundary.
use crate::framework::permissions::{init_obj_invariant, ObjInvariant, Permit, PermitList};
use crate::framework::permissions::{permit_objs, permit_versions};
use crate::framework::spec::sequential::{
    lemma_sequential_execution_executed_tasks, log_task_ids, sequential_execution, ExecutionState,
    Transaction,
};
use crate::framework::spec::versions::{advance_head, head_version};
use crate::framework::store::{write_data_objs, CommitStore, ReadWrite, StoreHandle};
use crate::framework::types::*;
use crate::verified_rt::pool::{LocalFuture, PoolHandle, TrustedPool};
mod attempt;
mod phase;
pub use attempt::ReadView;
use attempt::{execute, Attempt, Execution};
use phase::{commit_transaction, EpochPhase};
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

fn stale(reads: &HashSet<u64>, changed: &HashSet<u64>) -> (out: bool)
    ensures
        out == !reads@.disjoint(changed@),
{
    for key in iter: reads.iter()
        invariant
            iter.seq().unref().to_set() == reads@,
            forall|j: int| 0 <= j < iter.index() ==> !changed@.contains(*#[trigger] iter.seq()[j]),
    {
        if changed.contains(key) {
            return true;
        }
    }
    false
}

// Per-object invariant handles and exclusive permits retained between accepted transactions.
tracked struct AuthoritiesAndPermits {
    entries: IMap<ObjId, (Arc<ObjInvariant>, Permit)>,
}

impl AuthoritiesAndPermits {
    spec fn versions(self) -> IMap<ObjId, SeqNum> {
        IMap::new(|o: ObjId| self.entries.contains_key(o), |o: ObjId| self.entries[o].1.version())
    }

    // Each accepted transaction advances an object at most once, including read-only accesses.
    spec fn wf(self, accepted_count: nat) -> bool {
        forall|o: ObjId| #[trigger]
            self.entries.contains_key(o) ==> {
                let (inv, p) = self.entries[o];
                &&& p.wf() && p.obj == o
                &&& inv.constant() == (o, p.auth_id)
                &&& p.version().value <= INITIAL_VERSION + accepted_count
            }
    }

    /// Retain this transaction's invariant handles and advanced permits for subsequent transactions.
    proof fn restore_after_commit(
        tracked &mut self,
        tracked invariants: Seq<Arc<ObjInvariant>>,
        tracked permits: Seq<Permit>,
        accepted_count: nat,
    )
        requires
            old(self).wf(accepted_count),
            crate::framework::commit::permit_seq_matches_invariants(invariants, permits),
            forall|j: int|
                0 <= j < permits.len() ==> #[trigger] permits[j].wf() && permits[j].version().value
                    <= INITIAL_VERSION + accepted_count,
        ensures
            self.wf(accepted_count),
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
            assert(p.version().value <= INITIAL_VERSION + accepted_count);
            assert(original.take(original.len() - 1) == permits);
            assert(permit_versions(original) == permit_versions(permits).insert(
                p.obj,
                p.version(),
            ));
            self.restore_after_commit(invariants, permits, accepted_count);
            let ghost rest = self.versions();
            self.entries.tracked_insert(p.obj, (inv, p));
            assert(self.versions() =~= rest.insert(p.obj, p.version()));
        }
        assert(self.versions() =~= before.union_prefer_right(permit_versions(original)));
    }

    /// Transfer one permit per accessed object to a transaction, initializing unseen objects.
    proof fn take_for_transaction(
        tracked &mut self,
        objects: Set<u64>,
        accepted_count: nat,
    ) -> (tracked out: (Seq<Arc<ObjInvariant>>, Seq<Permit>))
        requires
            old(self).wf(accepted_count),
            objects.len() <= usize::MAX,
            INITIAL_VERSION + accepted_count < MAX_VERSION,
        ensures
            self.wf(accepted_count),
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
                    + accepted_count,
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
            let tracked (mut invariants, mut permits) = self.take_for_transaction(
                objects.remove(key),
                accepted_count,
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
#[verifier::prophetic]
spec fn completed_job<S: CommitStore, F: Fn(&mut ReadView<S>) -> (R, Vec<(ObjId, S::Value)>), R>(
    out: (F, Attempt<F, S::Value, R>, Tracked<EpochPhase::tickets>),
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

/// Drain all initial jobs before accepting any transaction, including after worker errors.
/// Return attempts in reverse order so the coordinator can pop them in input order.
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
) -> (out: Result<Vec<(F, Attempt<F, S::Value, R>)>, String>) where S::Value: 'static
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
    let mut jobs: Vec<PoolHandle<(F, Attempt<F, S::Value, R>, Tracked<EpochPhase::tickets>)>> =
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
            forall|j: int, out: (F, Attempt<F, S::Value, R>, Tracked<EpochPhase::tickets>)|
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
                (F, Attempt<F, S::Value, R>, Tracked<EpochPhase::tickets>),
            >)
                ensures
                    forall|out: (F, Attempt<F, S::Value, R>, Tracked<EpochPhase::tickets>)|
                     #[trigger]
                        future.predicate(out) ==> completed_job(
                            out,
                            task,
                            epoch,
                            task_id,
                            0,
                            **snapshot_store,
                        ),
                { LocalFuture::new(execute(shared, task, Tracked(ticket))) },
        );
        jobs.push(job);
    }

    let mut attempts: Vec<(F, Attempt<F, S::Value, R>)> = Vec::new();
    let mut failure = None;
    while jobs.len() > 0
        invariant
            n == input.len(),
            jobs.len() + attempts.len() <= n,
            log_prefix_len.instance_id() == phase.id(),
            log_prefix_len.value() == 0,
            readers.instance_id() == phase.id(),
            failure is None ==> readers.value() == jobs.len(),
            failure is None ==> jobs.len() + attempts.len() == n,
            forall|j: int, out: (F, Attempt<F, S::Value, R>, Tracked<EpochPhase::tickets>)|
                0 <= j < jobs.len() && #[trigger] jobs@[j].predicate(out) ==> completed_job(
                    out,
                    input[j],
                    phase.id(),
                    j as nat,
                    0,
                    **store,
                ),
            failure is None ==> forall|j: int|
                #![trigger attempts@[j]]
                0 <= j < attempts.len() ==> {
                    let index = n - 1 - j;
                    &&& attempts@[j].0 == input[index]
                    &&& attempts@[j].1.from(input[index], phase.id(), index as nat, 0, **store)
                },
        decreases jobs.len(),
    {
        let job = jobs.pop().unwrap();
        match job.join() {
            Ok((task, attempt, ticket)) => {
                let Tracked(ticket) = ticket;
                proof {
                    phase.finish(jobs.len() as nat, 0, log_prefix_len, readers, ticket);
                }
                attempts.push((task, attempt));
            },
            Err(error) => failure = Some(error),
        }
    }
    if let Some(error) = failure {
        return Err(error);
    }
    Ok(attempts)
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
) -> (out: Result<(F, Attempt<F, S::Value, R>), String>) where S::Value: 'static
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
            (F, Attempt<F, S::Value, R>, Tracked<EpochPhase::tickets>),
        >)
            ensures
                forall|out: (F, Attempt<F, S::Value, R>, Tracked<EpochPhase::tickets>)| #[trigger]
                    future.predicate(out) ==> completed_job(
                        out,
                        task,
                        epoch,
                        position,
                        position,
                        **snapshot_store,
                    ),
            { LocalFuture::new(execute(shared, task, Tracked(ticket))) },
    );
    match job.join() {
        Ok((task, attempt, ticket)) => {
            let Tracked(ticket) = ticket;
            proof {
                phase.finish(position, position, log_prefix_len, readers, ticket);
            }
            Ok((task, attempt))
        },
        Err(error) => Err(error),
    }
}

/// Successful epoch output, with private evidence for accepted executions and final versions.
#[verifier::reject_recursive_types(S)]
pub struct EpochOutput<S: CommitStore, R, F> {
    pub store: Arc<StoreHandle<S, ReadWrite>>,
    pub results: Vec<R>,
    executions: Tracked<Seq<Execution<F, S::Value, R>>>,
    log: Ghost<Seq<Transaction>>,
    state: Ghost<ExecutionState>,
}

/// Accepted attempts either ran at their input position or read no earlier written object.
#[verifier::prophetic]
spec fn accepted_executions<
    S: CommitStore,
    F: Fn(&mut ReadView<S>) -> (R, Vec<(ObjId, S::Value)>),
    R,
>(
    executions: Seq<Execution<F, S::Value, R>>,
    tasks: Seq<F>,
    results: Seq<R>,
    log: Seq<Transaction>,
    store: StoreHandle<S, ReadWrite>,
) -> bool {
    &&& executions.len() == results.len() == log.len()
    &&& executions.len() <= tasks.len()
    &&& forall|j: int|
        0 <= j < executions.len() ==> {
            let e = #[trigger] executions[j];
            &&& e.invoked(store)
            &&& e.task() == tasks[j]
            &&& e.task_id() == j
            &&& e.result() == results[j]
            &&& log[j].task_id == j
            &&& log[j].access_set == objects(e.reads()).union(write_data_objs(e.writes()))
            &&& e.log_prefix_len() == j || (e.log_prefix_len() == 0 && forall|k: int|
                0 <= k < j ==> objects(e.reads()).disjoint(
                    write_data_objs(#[trigger] executions[k].writes()),
                ))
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

    /// Every input task has one accepted, validated execution and its corresponding result.
    #[verifier::prophetic]
    pub closed spec fn completed(&self, tasks: Seq<F>) -> bool {
        &&& self.results.len() == tasks.len()
        &&& accepted_executions(self.executions@, tasks, self.results@, self.log@, *self.store)
    }
}

/// Speculate one epoch, then accept complete attempts in input order.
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
    let mut attempts = match speculate_epoch(
        &store,
        pool,
        tasks,
        Tracked(&phase),
        Tracked(&log_prefix_len),
        Tracked(&mut readers),
    ) {
        Ok(attempts) => attempts,
        Err(error) => return Err(error),
    };

    let mut changed: HashSet<u64> = HashSet::new();
    let mut results = Vec::new();
    let ghost mut written: ISet<ObjId> = ISet::empty();
    let ghost mut log: Seq<Transaction> = Seq::empty();
    let tracked mut accepted: Seq<Execution<F, S::Value, R>> = Seq::tracked_empty();
    let tracked mut authorities = AuthoritiesAndPermits { entries: IMap::tracked_empty() };
    let mut i = 0;
    while i < n
        invariant
            i <= n,
            n == input.len(),
            n < MAX_VERSION - INITIAL_VERSION,
            results.len() == i,
            attempts.len() == n - i,
            forall|j: int, view: &mut ReadView<S>|
                0 <= j < input.len() && view.reads().is_empty() ==> #[trigger] input[j].requires(
                    (view,),
                ),
            log_prefix_len.instance_id() == phase.id(),
            log_prefix_len.value() == i,
            readers.instance_id() == phase.id(),
            readers.value() == 0,
            forall|j: int|
                #![trigger attempts@[j]]
                0 <= j < attempts.len() ==> {
                    let index = n - 1 - j;
                    &&& attempts@[j].0 == input[index]
                    &&& attempts@[j].1.from(input[index], phase.id(), index as nat, 0, *store)
                },
            authorities.wf(i as nat),
            written.subset_of(objects(changed@)),
            forall|j: int|
                0 <= j < accepted.len() ==> write_data_objs(
                    #[trigger] accepted[j].writes(),
                ).subset_of(written),
            accepted_executions(accepted, input, results@, log, *store),
            log.len() == i,
            authorities.versions() == sequential_execution(log).object_versions,
        decreases n - i,
    {
        let (task, mut attempt) = attempts.pop().unwrap();
        assert(task == input[i as int]);
        if stale(&attempt.reads, &changed) {
            attempt =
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
        assert(attempt.wf());
        assert(attempt.execution@.log_prefix_len() == i || attempt.reads@.disjoint(changed@));
        assert(attempt.execution@.log_prefix_len() == i || objects(
            attempt.execution@.reads(),
        ).disjoint(written));
        let ghost accepted_execution = attempt.execution@;
        assert(accepted_execution.task() == input[i as int]);
        assert(accepted_execution.task_id() == i);
        assert(accepted_execution.log_prefix_len() == i || (accepted_execution.log_prefix_len() == 0
            && forall|k: int|
            0 <= k < accepted.len() ==> objects(accepted_execution.reads()).disjoint(
                write_data_objs(#[trigger] accepted[k].writes()),
            )));

        let ghost read_objects = attempt.reads@;
        let mut access = attempt.reads;
        for write in iter: attempt.writes.iter()
            invariant
                written.subset_of(objects(changed@)),
                objects(access@) == objects(read_objects).union(
                    write_data_objs(attempt.writes@.take(iter.index())),
                ),
                forall|j: int|
                    0 <= j < iter.index() ==> changed@.contains(#[trigger] attempt.writes@[j].0.id),
        {
            let ghost previous_access = access@;
            access.insert(write.0.id);
            changed.insert(write.0.id);
            proof {
                let before = attempt.writes@.take(iter.index());
                let after = attempt.writes@.take(iter.index() + 1);
                assert(after == before.push(*write));
                assert forall|object: ObjId| #[trigger]
                    write_data_objs(after).contains(object) == write_data_objs(before).insert(
                        write.0,
                    ).contains(object) by {
                    if write_data_objs(after).contains(object) {
                        let j = choose|j: int|
                            0 <= j < after.len() && #[trigger] after[j].0 == object;
                        if j < before.len() {
                            assert(before[j].0 == object);
                        }
                    } else if write_data_objs(before).contains(object) {
                        let j = choose|j: int|
                            0 <= j < before.len() && #[trigger] before[j].0 == object;
                        assert(after[j].0 == object);
                    } else if object == write.0 {
                        assert(after[before.len() as int].0 == object);
                    }
                }
                assert(write_data_objs(after) =~= write_data_objs(before).insert(write.0));
                assert(objects(access@) =~= objects(previous_access).insert(write.0));
                assert(objects(access@) =~= objects(read_objects).union(write_data_objs(after)));
            }
        }

        let ghost prior_versions = authorities.versions();
        let len = access.len();
        let tracked (invariants, permits) = authorities.take_for_transaction(access@, i as nat);
        let txn_permits = PermitList { len, permits: Tracked(permits) };
        assert(readers.value() == 0);
        let (advanced, _witness) = commit_transaction(
            &store,
            i as u64,
            &attempt.writes,
            Tracked(&invariants),
            txn_permits,
            Tracked(&phase),
            Tracked(&mut log_prefix_len),
            Tracked(&readers),
        );
        proof {
            authorities.restore_after_commit(invariants, advanced.permits.get(), (i + 1) as nat);
            assert(authorities.versions() =~= advance_head(prior_versions, objects(access@)));
            let ghost previous_log = log;
            log = log.push(Transaction { task_id: i as u64, access_set: objects(access@) });
            assert(log.drop_last() == previous_log);
            assert(authorities.versions() == sequential_execution(log).object_versions);
            written = written.union(write_data_objs(attempt.writes@));
            accepted.tracked_push(attempt.execution.get());
        }
        results.push(attempt.result);
        i += 1;
    }
    proof {
        lemma_sequential_execution_executed_tasks(log);
        assert forall|j: int| 0 <= j < input.len() implies #[trigger] log[j].task_id == j by {
            assert(accepted[j].task_id() == j);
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
            executions: Tracked(accepted),
            log: Ghost(log),
            state: Ghost(state),
        },
    )
}

} // verus!
