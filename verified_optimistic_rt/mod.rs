#![verifier::deprecated_postcondition_mut_ref_style(true)]
//! Epoch speculation with ordered acceptance through the shared commit boundary.
use crate::framework::commit::commit_effects;
use crate::framework::permissions::{init_obj_invariant, ObjInvariant, Permit, PermitList};
use crate::framework::permissions::{permit_objs, permit_versions};
use crate::framework::spec::sequential::{sequential_execution, Transaction};
use crate::framework::spec::versions::{advance_head, head_version};
use crate::framework::store::{write_data_objs, CommitStore, ReadWrite, StoreHandle, StoreWitness};
use crate::framework::types::*;
use crate::verified_rt::pool::{LocalFuture, PoolHandle, TrustedPool};
use std::collections::HashSet;
use std::sync::Arc;
use vstd::prelude::*;
use vstd::std_specs::hash::*;

verus! {

broadcast use {group_hash_axioms, vstd::seq::group_seq_lemmas, vstd::seq_lib::group_seq_properties};

spec fn objects(keys: Set<u64>) -> ISet<ObjId> {
    ISet::new(|o: ObjId| keys.contains(o.id))
}

#[verifier::reject_recursive_types(S)]
pub struct ReadView<'a, S: CommitStore> {
    store: &'a StoreHandle<S, ReadWrite>,
    reads: HashSet<u64>,
}

impl<S: CommitStore> ReadView<'_, S> {
    pub closed spec fn reads(&self) -> Set<u64> {
        self.reads@
    }

    pub fn get(&mut self, object: ObjId) -> (value: Option<S::Value>)
        ensures
            self.reads() == old(self).reads().insert(object.id),
    {
        self.reads.insert(object.id);
        self.store.read(&object)
    }
}

struct Attempt<V, R> {
    reads: HashSet<u64>,
    writes: Vec<(ObjId, V)>,
    result: R,
    // Number of accepted log entries before this attempt ran.
    log_prefix_len: Ghost<nat>,
}

// Callback determinism and absence of bypass access remain application assumptions.
#[verifier::external_body]
fn invoke<S: CommitStore, R, F: Fn(&mut ReadView<S>) -> (R, Vec<(ObjId, S::Value)>)>(
    task: &F,
    view: &mut ReadView<S>,
) -> (R, Vec<(ObjId, S::Value)>) {
    task(view)
}

async fn execute<S: CommitStore, R, F: Fn(&mut ReadView<S>) -> (R, Vec<(ObjId, S::Value)>)>(
    store: Arc<StoreHandle<S, ReadWrite>>,
    task: F,
    log_prefix_len: Ghost<nat>,
) -> (out: (F, Attempt<S::Value, R>))
    ensures
        out.0 == task,
        out.1.log_prefix_len@ == log_prefix_len@,
{
    let mut view = ReadView { store: &store, reads: HashSet::new() };
    let (result, writes) = invoke(&task, &mut view);
    (task, Attempt { reads: view.reads, writes, result, log_prefix_len })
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

/// Run initial attempts and drain every worker before returning, even after a failure.
/// Return attempts in reverse order so the coordinator can pop them in input order.
fn speculate_epoch<
    S: CommitStore + 'static,
    R: Send + 'static,
    F: Fn(&mut ReadView<S>) -> (R, Vec<(ObjId, S::Value)>) + Send + 'static,
>(store: &Arc<StoreHandle<S, ReadWrite>>, pool: &TrustedPool, tasks: Vec<F>) -> (out: Result<
    Vec<(F, Attempt<S::Value, R>)>,
    String,
>) where S::Value: 'static
    ensures
        out is Ok ==> out->Ok_0.len() == tasks.len(),
        out is Ok ==> forall|j: int|
            0 <= j < out->Ok_0.len() ==> #[trigger] out->Ok_0@[j].0 == tasks@[tasks.len() - 1 - j],
        out is Ok ==> forall|j: int|
            0 <= j < out->Ok_0.len() ==> #[trigger] out->Ok_0@[j].1.log_prefix_len@ == 0,
{
    let n = tasks.len();
    let ghost input = tasks@;
    // Speculate against the epoch-start store before accepting any task.
    let mut jobs: Vec<PoolHandle<(F, Attempt<S::Value, R>)>> = Vec::new();
    for task in submit: tasks.into_iter()
        invariant
            jobs.len() == submit.index(),
            submit.seq() == input,
            n == input.len(),
            forall|j: int, out: (F, Attempt<S::Value, R>)|
                0 <= j < jobs.len() && #[trigger] jobs@[j].predicate(out) ==> out.1.log_prefix_len@
                    == 0 && out.0 == input[j],
    {
        let shared = store.clone();
        let job = pool.submit(
            move || -> (future: LocalFuture<(F, Attempt<S::Value, R>)>)
                ensures
                    forall|out: (F, Attempt<S::Value, R>)| #[trigger]
                        future.predicate(out) ==> out.1.log_prefix_len@ == 0 && out.0 == task,
                { LocalFuture::new(execute(shared, task, Ghost(0nat))) },
        );
        jobs.push(job);
    }

    // Join every job before any task can publish effects, including after a worker failure.
    let mut attempts: Vec<(F, Attempt<S::Value, R>)> = Vec::new();
    let mut failure = None;
    while jobs.len() > 0
        invariant
            n == input.len(),
            jobs.len() + attempts.len() <= n,
            failure is None ==> jobs.len() + attempts.len() == n,
            forall|j: int, out: (F, Attempt<S::Value, R>)|
                0 <= j < jobs.len() && #[trigger] jobs@[j].predicate(out) ==> out.1.log_prefix_len@
                    == 0 && out.0 == input[j],
            forall|j: int|
                0 <= j < attempts.len() ==> #[trigger] attempts@[j].1.log_prefix_len@ == 0,
            failure is None ==> forall|j: int|
                0 <= j < attempts.len() ==> #[trigger] attempts@[j].0 == input[n - 1 - j],
        decreases jobs.len(),
    {
        let job = jobs.pop().unwrap();
        match job.join() {
            Ok(attempt) => attempts.push(attempt),
            Err(error) => failure = Some(error),
        }
    }
    if let Some(error) = failure {
        return Err(error);
    }
    Ok(attempts)
}

/// Rerun one stale transaction against the current committed prefix and wait for its result.
fn retry_transaction<
    S: CommitStore + 'static,
    R: Send + 'static,
    F: Fn(&mut ReadView<S>) -> (R, Vec<(ObjId, S::Value)>) + Send + 'static,
>(
    store: &Arc<StoreHandle<S, ReadWrite>>,
    pool: &TrustedPool,
    task: F,
    log_prefix_len: Ghost<nat>,
) -> (out: Result<(F, Attempt<S::Value, R>), String>) where S::Value: 'static
    ensures
        out is Ok ==> out->Ok_0.0 == task && out->Ok_0.1.log_prefix_len@ == log_prefix_len@,
{
    let shared = store.clone();
    let job = pool.submit(
        move || -> (future: LocalFuture<(F, Attempt<S::Value, R>)>)
            ensures
                forall|out: (F, Attempt<S::Value, R>)| #[trigger]
                    future.predicate(out) ==> out.1.log_prefix_len@ == log_prefix_len@ && out.0
                        == task,
            { LocalFuture::new(execute(shared, task, log_prefix_len)) },
    );
    job.join()
}

/// One epoch consumes its store; a panic cannot return a partially reusable runtime.
/// Callbacks must use only tracked reads and immutable inputs, with no external effects.
pub fn run_epoch<
    S: CommitStore + 'static,
    R: Send + 'static,
    F: Fn(&mut ReadView<S>) -> (R, Vec<(ObjId, S::Value)>) + Send + 'static,
>(store: S, pool: &TrustedPool, tasks: Vec<F>) -> (out: Result<
    (Arc<StoreHandle<S, ReadWrite>>, Vec<R>),
    String,
>) where S::Value: 'static
    requires
        tasks.len() < MAX_VERSION - INITIAL_VERSION,
    ensures
        out is Ok ==> out->Ok_0.1.len() == tasks.len(),
{
    let store = Arc::new(StoreHandle::new(store));
    let n = tasks.len();
    let ghost input = tasks@;

    let mut attempts = match speculate_epoch(&store, pool, tasks) {
        Ok(attempts) => attempts,
        Err(error) => return Err(error),
    };

    // Accept one transaction per iteration, tracking earlier writes and the sequential log.
    let mut changed: HashSet<u64> = HashSet::new();
    let mut results = Vec::new();
    let ghost mut written: ISet<ObjId> = ISet::empty();
    let ghost mut log: Seq<Transaction> = Seq::empty();
    let tracked mut applications = Seq::<StoreWitness<S::Value>>::tracked_empty();
    let tracked mut authorities = AuthoritiesAndPermits { entries: IMap::tracked_empty() };
    let mut i = 0;
    while i < n
        invariant
            i <= n,
            n == input.len(),
            n < MAX_VERSION - INITIAL_VERSION,
            results.len() == i,
            attempts.len() == n - i,
            forall|j: int|
                0 <= j < attempts.len() ==> #[trigger] attempts@[j].1.log_prefix_len@ == 0,
            authorities.wf(i as nat),
            forall|j: int|
                0 <= j < attempts.len() ==> #[trigger] attempts@[j].0 == input[n - 1 - j],
            written.subset_of(objects(changed@)),
            log.len() == i,
            applications.len() == i,
            forall|j: int|
                0 <= j < applications.len() ==> {
                    &&& #[trigger] applications[j].store_id() == store.id()
                    &&& applications[j].run_id() == store.id()
                    &&& applications[j].task_id() == j
                    &&& applications[j].task_id() == log[j].task_id
                    &&& applications[j].input_permits().objs() == log[j].access_set
                },
            authorities.versions() == sequential_execution(log).object_versions,
        decreases n - i,
    {
        let (task, mut attempt) = attempts.pop().unwrap();
        assert(task == input[i as int]);

        // Replace a stale attempt by rerunning it after all previously accepted tasks.
        if stale(&attempt.reads, &changed) {
            attempt =
            match retry_transaction(&store, pool, task, Ghost(i as nat)) {
                Ok((retried, replacement)) => {
                    assert(retried == input[i as int]);
                    replacement
                },
                Err(error) => return Err(error),
            };
        }
        assert(attempt.log_prefix_len@ == i || attempt.reads@.disjoint(changed@));

        // Reuse the recorded read set; add write IDs only after validation.
        let ghost read_objects = attempt.reads@;
        let mut access = attempt.reads;
        for write in iter: attempt.writes.iter()
            invariant
                written.subset_of(objects(changed@)),
                read_objects.subset_of(access@),
                forall|j: int|
                    0 <= j < iter.index() ==> access@.contains(#[trigger] attempt.writes@[j].0.id)
                        && changed@.contains(attempt.writes@[j].0.id),
        {
            access.insert(write.0.id);
            changed.insert(write.0.id);
        }

        // Commit this transaction's writes with one permit per accessed object.
        let ghost prior_versions = authorities.versions();
        let len = access.len();
        let tracked (invariants, permits) = authorities.take_for_transaction(access@, i as nat);
        let txn_permits = PermitList { len, permits: Tracked(permits) };
        let committed = commit_effects(
            &store,
            Ghost(store.id()),
            i as u64,
            &attempt.writes,
            Tracked(&invariants),
            txn_permits,
        );
        let (advanced, Tracked(witness)) = committed.release(
            Ghost(store.id()),
            Ghost(store.id()),
            Ghost(i as u64),
            Ghost(attempt.writes@),
        );
        proof {
            assert(witness.input_permits().objs() == objects(access@));
            authorities.restore_after_commit(invariants, advanced.permits.get(), (i + 1) as nat);
            assert(authorities.versions() =~= advance_head(prior_versions, objects(access@)));

            // Extend the reference log and show that its versions match the retained permits.
            let ghost prefix = log;
            log = log.push(Transaction { task_id: i as u64, access_set: objects(access@) });
            assert(log.drop_last() == prefix);
            assert(authorities.versions() == sequential_execution(log).object_versions);
            applications.tracked_push(witness);
            written = written.union(write_data_objs(attempt.writes@));
        }
        results.push(attempt.result);
        i += 1;
    }
    Ok((store, results))
}

} // verus!
