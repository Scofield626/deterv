//! The public epoch theorem is available to verified callers, including empty footprints and reused storage.
#[path = "../../framework/mod.rs"]
pub mod framework;
#[path = "../../verified_optimistic_rt/mod.rs"]
pub mod verified_optimistic_rt;
#[path = "../../verified_rt/mod.rs"]
pub mod verified_rt;

use framework::proof::history::lemma_append;
use framework::spec::history::*;
use framework::spec::task::*;
use framework::store::{CommitStore, Optimistic, StoreHandle};
use framework::types::*;
use verified_optimistic_rt::{
    invoked_as, no_panic, run_epoch, run_epoch_to_completion, EpochOutput, InMemoryOptimisticStore,
    ReadView,
};
use verified_rt::pool::no_pool_job_panics;
use verified_rt::task::spawn_requires;
use verified_rt::{Runtime, TaskSpec, TrustedPool, VTaskId};
use vstd::prelude::*;

verus! {

/// Return the value of `read`, if any, and write `write`, if any.
pub open spec fn probe(
    values: IMap<ObjId, u64>,
    read: Option<ObjId>,
    write: Option<(ObjId, u64)>,
) -> TaskOutput<u64, Option<u64>> {
    TaskOutput {
        result: match read {
            Some(x) => values.get(x),
            None => None,
        },
        writes: match write {
            Some(write) => seq![write],
            None => seq![],
        },
    }
}

/// Read and write at most one object each.
#[derive(Clone, Copy)]
pub struct Probe {
    pub read: Option<ObjId>,
    pub write: Option<(ObjId, u64)>,
}

impl Task<u64> for Probe {
    type Output = Option<u64>;

    open spec fn semantics(&self, state: IMap<ObjId, u64>) -> TaskOutput<u64, Option<u64>> {
        probe(state, self.read, self.write)
    }

    fn run<View: TaskView<u64>>(&self, view: &mut View) -> (out: (Option<u64>, Vec<(ObjId, u64)>)) {
        let result = match self.read {
            Some(x) => view.get(x),
            None => None,
        };
        let mut writes = Vec::new();
        if let Some(write) = self.write {
            writes.push(write);
        }
        (result, writes)
    }
}

pub fn completion_contract(
    pool: &TrustedPool,
    storage: InMemoryOptimisticStore<u64>,
    epoch_local_committed: InMemoryOptimisticStore<u64>,
    count: usize,
    reads_object: bool,
) {
    let read = if reads_object {
        Some(ObjId { id: 0 })
    } else {
        None
    };
    let task = Probe { read, write: None };
    let mut tasks = Vec::new();
    let mut i = 0;
    while i < count
        invariant
            i <= count,
            tasks.len() == i,
            forall|j: int| 0 <= j < tasks.len() ==> #[trigger] tasks@[j] == task,
        decreases count - i,
    {
        tasks.push(task);
        i += 1;
    }
    let ghost input = tasks@;
    let store = StoreHandle::new_optimistic(storage);
    let mut epoch_local_committed = StoreHandle::new_optimistic(epoch_local_committed);
    epoch_local_committed.clear();
    let ghost initial = store.values();
    match run_epoch(store, &mut epoch_local_committed, pool, tasks) {
        Ok(output) => {
            assert(output.completed(input, initial));
            assert(output.result_values().len() == count);
            assert(epoch_local_committed.values() == IMap::<ObjId, u64>::empty());
        },
        Err(_) => {
            // Only a panic in a pool job or in the task can fail the epoch.
            assert(!no_pool_job_panics() || !no_panic(task));
        },
    }
}

/// Verified callers can reuse the returned store and the emptied epoch-local committed store.
/// A failed epoch can leave commits in the epoch-local committed store, so reuse needs `clear`.
pub fn chained_epochs(
    pool: &TrustedPool,
    storage: InMemoryOptimisticStore<u64>,
    next_storage: InMemoryOptimisticStore<u64>,
    epoch_local_committed: InMemoryOptimisticStore<u64>,
) {
    let task = Probe { read: Some(ObjId { id: 0 }), write: None };
    let mut tasks = Vec::new();
    tasks.push(task);
    let mut next = Vec::new();
    next.push(task);
    let mut epoch_local_committed = StoreHandle::new_optimistic(epoch_local_committed);
    epoch_local_committed.clear();
    match run_epoch(StoreHandle::new_optimistic(storage), &mut epoch_local_committed, pool, tasks) {
        Ok(output) => {
            let _ = run_epoch(output.into_store(), &mut epoch_local_committed, pool, next);
        },
        Err(_) => {
            if !cfg!(reject_uncleared_epoch_local_committed) {
                epoch_local_committed.clear();
            }
            let _ = run_epoch(
                StoreHandle::new_optimistic(next_storage),
                &mut epoch_local_committed,
                pool,
                next,
            );
        },
    }
}

type St = InMemoryOptimisticStore<u64>;

/// The runtime completion theorem exposes completion and serial results for arbitrary finite input.
/// Omitting either no-panic premise must fail.
pub fn conditional_serial_completion<T: Task<u64, Output = Option<u64>> + Send + 'static>(
    pool: &TrustedPool,
    store: StoreHandle<St, Optimistic>,
    epoch_local_committed: &mut StoreHandle<St, Optimistic>,
    tasks: Vec<T>,
) -> (output: EpochOutput<St, Option<u64>, T>)
    requires
        !cfg!(reject_optimistic_pool_success) ==> no_pool_job_panics(),
        forall|j: int|
            0 <= j < tasks.len() && !cfg!(reject_optimistic_callback_success) ==> no_panic(
                #[trigger] tasks@[j],
            ),
        old(epoch_local_committed).values() == IMap::<ObjId, u64>::empty(),
    ensures
        output.completed(tasks@, store.values()),
        output.result_values() == sequential_outputs(
            store.values(),
            task_semantics(tasks@),
        ).map_values(|o: TaskOutput<u64, Option<u64>>| o.result),
        output.storage_values() == values_after(
            store.values(),
            sequential_outputs(store.values(), task_semantics(tasks@)),
        ),
        final(epoch_local_committed).values() == IMap::<ObjId, u64>::empty(),
{
    run_epoch_to_completion(store, epoch_local_committed, pool, tasks)
}

/// A task that follows its specification gets the sequential results and stored values.
pub fn serial_results(
    pool: &TrustedPool,
    storage: InMemoryOptimisticStore<u64>,
    epoch_local_committed: InMemoryOptimisticStore<u64>,
) {
    let x = ObjId { id: 0 };
    // Return the current value of `x`, then overwrite it with 7.
    let task = Probe { read: Some(x), write: Some((x, 7)) };
    // Invoke the task twice: the second execution must read the first one's write.
    let mut tasks = Vec::new();
    tasks.push(task);
    tasks.push(task);
    let ghost input = tasks@;
    let store = StoreHandle::new_optimistic(storage);
    let mut epoch_local_committed = StoreHandle::new_optimistic(epoch_local_committed);
    epoch_local_committed.clear();
    let ghost initial = store.values();
    if let Ok(output) = run_epoch(store, &mut epoch_local_committed, pool, tasks) {
        // Apply the epoch theorem with each task's specification.
        proof {
            output.lemma_serial_results(input, initial);
            reveal_with_fuel(sequential_outputs, 3);
            reveal_with_fuel(values_after, 3);
        }
        // The first task reads the epoch-start value; the second reads the first task's write.
        let results = output.results();
        assert(results@[0] == initial.get(x));
        assert(results@[1] == Some(7u64));
        let store = output.into_store();
        assert(store.values().get(x) == Some(7u64));
    }
}

/// T0 writes x := 7; a T1 that observed the initial x is stale, one that observed 7 is fresh.
proof fn stale_and_fresh_histories(x: ObjId, initial: IMap<ObjId, u64>)
    requires
        initial.get(x) != Some(7u64),
{
    let write = TracedTask { reads: seq![], writes: seq![(x, 7u64)] };
    let stale = seq![write, TracedTask { reads: seq![(x, initial.get(x))], writes: seq![] }];
    reveal_with_fuel(replay, 2);
    reveal_with_fuel(apply_writes, 2);
    assert(stale[1].reads[0] == (x, initial.get(x)));
    assert(!traced_task_ok(replay(initial, stale, 1), stale[1]));
    assert(!sequential(initial, stale));
    let fresh = TracedTask { reads: seq![(x, Some(7u64))], writes: seq![] };
    lemma_append(initial, seq![], write);
    lemma_append(initial, seq![write], fresh);
    assert(sequential(initial, seq![write, fresh]));
    // A read observes the state before its own writes.
    let own = TracedTask { reads: seq![(x, Some(7u64))], writes: seq![(x, 7u64)] };
    assert(replay(initial, seq![own], 0).get(x) != own.reads[0].1);
    assert(!sequential(initial, seq![own]));
}

/// The sequential history shows that the second task read the first task's write.
pub fn observed_write(
    pool: &TrustedPool,
    storage: InMemoryOptimisticStore<u64>,
    epoch_local_committed: InMemoryOptimisticStore<u64>,
) {
    let x = ObjId { id: 0 };
    let task = Probe { read: Some(x), write: Some((x, 7)) };
    let mut tasks = Vec::new();
    tasks.push(task);
    tasks.push(task);
    let ghost input = tasks@;
    let store = StoreHandle::new_optimistic(storage);
    let mut epoch_local_committed = StoreHandle::new_optimistic(epoch_local_committed);
    epoch_local_committed.clear();
    let ghost initial = store.values();
    if let Ok(output) = run_epoch(store, &mut epoch_local_committed, pool, tasks) {
        proof {
            output.lemma_history_sequential(input, initial);
            let history = output.history();
            let before = replay(initial, history, 1);
            // T1 ran from a view whose reads all observed `before`, so its contract holds there.
            assert(invoked_as::<St, Probe, Option<u64>>(
                task,
                history[1],
                output.result_values()[1],
            ));
            let (view, out) = choose|view: &mut ReadView<St>, out: (Option<u64>, Vec<(ObjId, u64)>)|

                {
                    &&& #[trigger] call_ensures(Probe::run::<ReadView<St>>, (&task, view), out)
                    &&& history[1].reads == final(view).read_seq().map_values(
                        |o: ObjId| (o, view.state().get(o)),
                    )
                    &&& out.0 == output.result_values()[1]
                };
            assert(traced_task_ok(before, history[1]));
            assert forall|o: ObjId| #[trigger]
                final(view).reads().contains(o) implies view.state().get(o) == before.get(o) by {
                let k = choose|k: int|
                    0 <= k < final(view).read_seq().len() && final(view).read_seq()[k] == o;
                assert(history[1].reads[k] == (o, view.state().get(o)));
            }
            assert(task.semantics(before) == task.semantics(view.state()));
            reveal_with_fuel(replay, 2);
            reveal_with_fuel(apply_writes, 2);
        }
        let results = output.results();
        assert(results@[1] == Some(7u64));
    }
}

/// Both runtimes invoke one task value, and both results follow its specification.
pub fn shared_task<S: CommitStore<Value = u64> + 'static>(
    rt: &mut Runtime<S>,
    spec: TaskSpec,
    id: VTaskId,
    pool: &TrustedPool,
    storage: InMemoryOptimisticStore<u64>,
    epoch_local_committed: InMemoryOptimisticStore<u64>,
)
    requires
        old(rt).wf(),
        spawn_requires(old(rt).state(), id.id(), spec.view()),
{
    let task = Probe { read: Some(ObjId { id: 0 }), write: None };
    let ghost inputs = rt.inputs(spec.view());
    let handle = rt.spawn(spec, id, task);
    assert(handle.result() == task.semantics(inputs).result);
    let mut tasks = Vec::new();
    tasks.push(task);
    let ghost input = tasks@;
    let store = StoreHandle::new_optimistic(storage);
    let ghost initial = store.values();
    let mut epoch_local_committed = StoreHandle::new_optimistic(epoch_local_committed);
    epoch_local_committed.clear();
    if let Ok(output) = run_epoch(store, &mut epoch_local_committed, pool, tasks) {
        proof {
            output.lemma_serial_results(input, initial);
            reveal_with_fuel(sequential_outputs, 2);
        }
        assert(output.result_values()[0] == task.semantics(initial).result);
    }
}

} // verus!
