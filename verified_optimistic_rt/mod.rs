#![verifier::deprecated_postcondition_mut_ref_style(true)]
//! Epoch speculation with ordered acceptance through the shared commit boundary.
use crate::framework::commit::commit_effects;
use crate::framework::permissions::{init_obj_invariant, ObjInvariant, Permit, PermitList};
use crate::framework::permissions::{permit_objs, permit_versions};
use crate::framework::spec::sequential::{sequential_execution, Transaction};
use crate::framework::spec::versions::{advance_head, head_version};
use crate::framework::store::{write_data_objs, CommitStore, ReadWrite, StoreHandle};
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
    reads: Vec<u64>,
}

impl<S: CommitStore> ReadView<'_, S> {
    pub closed spec fn reads(&self) -> Seq<u64> {
        self.reads@
    }

    pub fn get(&mut self, object: ObjId) -> (value: Option<S::Value>)
        ensures
            self.reads() == old(self).reads().push(object.id),
    {
        self.reads.push(object.id);
        self.store.read(&object)
    }
}

struct Attempt<V, R> {
    reads: Vec<u64>,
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
    let mut view = ReadView { store: &store, reads: Vec::new() };
    let (result, writes) = invoke(&task, &mut view);
    (task, Attempt { reads: view.reads, writes, result, log_prefix_len })
}

fn stale(reads: &Vec<u64>, changed: &HashSet<u64>) -> (out: bool)
    ensures
        out == exists|j: int| 0 <= j < reads.len() && changed@.contains(#[trigger] reads@[j]),
{
    let mut i = 0;
    while i < reads.len()
        invariant
            i <= reads.len(),
            forall|j: int| 0 <= j < i ==> !changed@.contains(#[trigger] reads@[j]),
        decreases reads.len() - i,
    {
        if changed.contains(&reads[i]) {
            return true;
        }
        i += 1;
    }
    false
}

// The coordinator retains the same authority and permit across accepted accesses.
tracked struct Permits {
    entries: IMap<ObjId, (Arc<ObjInvariant>, Permit)>,
}

impl Permits {
    spec fn head(self) -> IMap<ObjId, SeqNum> {
        IMap::new(|o: ObjId| self.entries.contains_key(o), |o: ObjId| self.entries[o].1.version())
    }

    spec fn wf(self, bound: nat) -> bool {
        forall|o: ObjId| #[trigger]
            self.entries.contains_key(o) ==> {
                let (inv, p) = self.entries[o];
                &&& p.wf() && p.obj == o
                &&& inv.constant() == (o, p.auth_id)
                &&& p.version().value <= INITIAL_VERSION + bound
            }
    }

    proof fn put(
        tracked &mut self,
        tracked invs: Seq<Arc<ObjInvariant>>,
        tracked ps: Seq<Permit>,
        bound: nat,
    )
        requires
            old(self).wf(bound),
            crate::framework::commit::permit_seq_matches_invariants(invs, ps),
            forall|j: int|
                0 <= j < ps.len() ==> #[trigger] ps[j].wf() && ps[j].version().value
                    <= INITIAL_VERSION + bound,
        ensures
            self.wf(bound),
            self.head() == old(self).head().union_prefer_right(permit_versions(ps)),
        decreases ps.len(),
    {
        let ghost before = self.head();
        let ghost original = ps;
        let tracked mut invs = invs;
        let tracked mut ps = ps;
        if ps.len() > 0 {
            let tracked p = ps.tracked_pop();
            let tracked inv = invs.tracked_pop();
            assert(p.wf() && p.obj == inv.constant().0 && p.auth_id == inv.constant().1);
            assert(p.version().value <= INITIAL_VERSION + bound);
            assert(original.take(original.len() - 1) == ps);
            assert(permit_versions(original) == permit_versions(ps).insert(p.obj, p.version()));
            self.put(invs, ps, bound);
            let ghost rest = self.head();
            self.entries.tracked_insert(p.obj, (inv, p));
            assert(self.head() =~= rest.insert(p.obj, p.version()));
        }
        assert(self.head() =~= before.union_prefer_right(permit_versions(original)));
    }

    proof fn take(tracked &mut self, objects: Set<u64>, bound: nat) -> (tracked out: (
        Seq<Arc<ObjInvariant>>,
        Seq<Permit>,
    ))
        requires
            old(self).wf(bound),
            objects.len() <= usize::MAX,
            INITIAL_VERSION + bound < MAX_VERSION,
        ensures
            self.wf(bound),
            self.entries == old(self).entries.restrict(
                ISet::new(|o: ObjId| !objects.contains(o.id)),
            ),
            out.1.len() == objects.len(),
            permit_versions(out.1) == IMap::new(
                |o: ObjId| objects.contains(o.id),
                |o: ObjId| head_version(old(self).head(), o),
            ),
            (PermitList { len: out.1.len() as usize, permits: Tracked(out.1) }).wf(),
            forall|j: int|
                0 <= j < out.1.len() ==> #[trigger] out.1[j].version().value <= INITIAL_VERSION
                    + bound,
            crate::framework::commit::permit_seq_matches_invariants(out.0, out.1),
            permit_objs(out.1) == ISet::new(|o: ObjId| objects.contains(o.id)),
        decreases objects.len(),
    {
        let ghost prior = self.head();
        if objects.is_empty() {
            (Seq::tracked_empty(), Seq::tracked_empty())
        } else {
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
            let tracked (mut invs, mut ps) = self.take(objects.remove(key), bound);
            let ghost before = ps;
            ps.tracked_push(permit);
            assert(ps.take(ps.len() - 1) == before);
            assert(permit_versions(ps) == permit_versions(before).insert(
                permit.obj,
                permit.version(),
            ));
            assert forall|o: ObjId| #[trigger]
                permit_objs(ps).contains(o) == objects.contains(o.id) by {
                if o == obj {
                    assert(ps[before.len() as int].obj == o);
                } else if objects.contains(o.id) {
                    assert(permit_objs(before).contains(o));
                    let j = choose|j: int| 0 <= j < before.len() && #[trigger] before[j].obj == o;
                    assert(ps[j].obj == o);
                } else if permit_objs(ps).contains(o) {
                    let j = choose|j: int| 0 <= j < ps.len() && #[trigger] ps[j].obj == o;
                    if j < before.len() {
                        assert(permit_objs(before).contains(o));
                    }
                }
            }
            assert(permit_objs(ps) =~= ISet::new(|o: ObjId| objects.contains(o.id)));
            assert forall|j: int| 0 <= j < before.len() implies #[trigger] before[j].obj != obj by {
                assert(permit_objs(before).contains(before[j].obj));
            }
            invs.tracked_push(inv);
            assert(permit_versions(ps) =~= IMap::new(
                |o: ObjId| objects.contains(o.id),
                |o: ObjId| head_version(prior, o),
            ));
            (invs, ps)
        }
    }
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
    // Accept tasks in input order, tracking earlier writes and the sequential log.

    let mut changed: HashSet<u64> = HashSet::new();
    let mut results = Vec::new();
    let ghost mut written: ISet<ObjId> = ISet::empty();
    let ghost mut log: Seq<Transaction> = Seq::empty();
    let tracked mut permits = Permits { entries: IMap::tracked_empty() };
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
            permits.wf(i as nat),
            forall|j: int|
                0 <= j < attempts.len() ==> #[trigger] attempts@[j].0 == input[n - 1 - j],
            written.subset_of(objects(changed@)),
            log.len() == i,
            permits.head() == sequential_execution(log).object_versions,
        decreases n - i,
    {
        let (task, mut attempt) = attempts.pop().unwrap();
        assert(task == input[i as int]);

        // Replace a stale attempt by rerunning it after all previously accepted tasks.
        if stale(&attempt.reads, &changed) {
            let shared = store.clone();
            let log_prefix_len = Ghost(i as nat);
            let job = pool.submit(
                move || -> (future: LocalFuture<(F, Attempt<S::Value, R>)>)
                    ensures
                        forall|out: (F, Attempt<S::Value, R>)| #[trigger]
                            future.predicate(out) ==> out.1.log_prefix_len@ == log_prefix_len@
                                && out.0 == task,
                    { LocalFuture::new(execute(shared, task, log_prefix_len)) },
            );
            attempt =
            match job.join() {
                Ok((retried, replacement)) => {
                    assert(retried == input[i as int]);
                    replacement
                },
                Err(error) => return Err(error),
            };
        }
        assert(attempt.log_prefix_len@ == i || (forall|j: int|
            0 <= j < attempt.reads.len() ==> !changed@.contains(#[trigger] attempt.reads@[j])));

        // Collect this attempt's accesses and record its writes for later conflict checks.
        let mut access = HashSet::new();
        for key in iter: attempt.reads.iter()
            invariant
                forall|j: int|
                    0 <= j < iter.index() ==> access@.contains(#[trigger] attempt.reads@[j]),
        {
            access.insert(*key);
        }
        for write in iter: attempt.writes.iter()
            invariant
                written.subset_of(objects(changed@)),
                forall|j: int|
                    0 <= j < attempt.reads.len() ==> access@.contains(#[trigger] attempt.reads@[j]),
                forall|j: int|
                    0 <= j < iter.index() ==> access@.contains(#[trigger] attempt.writes@[j].0.id)
                        && changed@.contains(attempt.writes@[j].0.id),
        {
            access.insert(write.0.id);
            changed.insert(write.0.id);
        }

        // Commit with permits for every accessed object, then retain the advanced permits.
        let ghost prior_head = permits.head();
        let len = access.len();
        let tracked (invs, ps) = permits.take(access@, i as nat);
        let batch = PermitList { len, permits: Tracked(ps) };
        let (advanced, _witness) = commit_effects(
            &store,
            i as u64,
            &attempt.writes,
            Tracked(&invs),
            batch,
        );
        proof {
            permits.put(invs, advanced.permits.get(), (i + 1) as nat);
            assert(permits.head() =~= advance_head(prior_head, objects(access@)));

            // Extend the reference log and show that its versions match the retained permits.
            let ghost prefix = log;
            log = log.push(Transaction { task_id: i as u64, access_set: objects(access@) });
            assert(log.drop_last() == prefix);
            assert(permits.head() == sequential_execution(log).object_versions);
            written = written.union(write_data_objs(attempt.writes@));
        }
        results.push(attempt.result);
        i += 1;
    }
    Ok((store, results))
}

} // verus!
