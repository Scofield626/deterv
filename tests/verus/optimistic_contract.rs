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
use framework::store::{Optimistic, StoreHandle};
use framework::types::*;
use verified_optimistic_rt::{
    deterministic_optimistic_task, does_not_panic, read_set, run_epoch, run_epoch_to_completion,
    EpochOutput, InMemoryOptimisticStore, ReadView,
};
use verified_rt::pool::no_pool_job_panics;
use verified_rt::TrustedPool;
use vstd::prelude::*;

verus! {

pub fn completion_contract(
    pool: &TrustedPool,
    storage: InMemoryOptimisticStore<u64>,
    epoch_local_committed: InMemoryOptimisticStore<u64>,
    count: usize,
    reads_object: bool,
) {
    let task = move |view: &mut ReadView<InMemoryOptimisticStore<u64>>| -> (
        Option<u64>,
        Vec<(ObjId, u64)>,
    )
        {
            let result = if reads_object {
                view.get(ObjId { id: 0 })
            } else {
                None
            };
            (result, Vec::new())
        };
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
            // Only a panic in a pool job or in the callback can fail the epoch.
            assert(!no_pool_job_panics() || !does_not_panic(task));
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
    let task = |view: &mut ReadView<InMemoryOptimisticStore<u64>>| -> (
        Option<u64>,
        Vec<(ObjId, u64)>,
    )
        { (view.get(ObjId { id: 0 }), Vec::new()) };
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

type Reader<'a> = ReadView<'a, St>;

type Output = (Option<u64>, Vec<(ObjId, u64)>);

/// The runtime completion theorem exposes completion and serial results for arbitrary finite input.
/// Omitting either no-panic premise must fail, including when task semantics are supplied.
pub fn conditional_serial_completion<F: Fn(&mut Reader) -> Output + Send + 'static>(
    pool: &TrustedPool,
    store: StoreHandle<St, Optimistic>,
    epoch_local_committed: &mut StoreHandle<St, Optimistic>,
    tasks: Vec<F>,
    Ghost(semantics): Ghost<Seq<TaskSemantics<u64, Option<u64>>>>,
) -> (output: EpochOutput<St, Option<u64>, F>)
    requires
        !cfg!(reject_optimistic_pool_success) ==> no_pool_job_panics(),
        forall|j: int|
            0 <= j < tasks.len() && !cfg!(reject_optimistic_callback_success) ==> does_not_panic(
                #[trigger] tasks@[j],
            ),
        old(epoch_local_committed).values() == IMap::<ObjId, u64>::empty(),
        semantics.len() == tasks.len(),
        forall|j: int|
            0 <= j < tasks.len() ==> #[trigger] deterministic_optimistic_task::<St, F, Option<u64>>(
                tasks@[j],
                semantics[j],
            ),
        forall|j: int, view: &mut Reader|
            0 <= j < tasks.len() ==> #[trigger] tasks@[j].requires((view,)),
    ensures
        output.completed(tasks@, store.values()),
        output.result_values() == sequential_outputs(store.values(), semantics).map_values(
            |o: TaskOutput<u64, Option<u64>>| o.result,
        ),
        output.storage_values() == values_after(
            store.values(),
            sequential_outputs(store.values(), semantics),
        ),
        final(epoch_local_committed).values() == IMap::<ObjId, u64>::empty(),
{
    run_epoch_to_completion(store, epoch_local_committed, pool, tasks, Ghost(semantics))
}

/// Return the current value of `x`, then overwrite it with 7.
pub open spec fn overwrite(values: IMap<ObjId, u64>, x: ObjId) -> TaskOutput<u64, Option<u64>> {
    TaskOutput { result: values.get(x), writes: seq![(x, 7u64)] }
}

/// A callback that follows its specification gets the sequential results and stored values.
pub fn serial_results(
    pool: &TrustedPool,
    storage: InMemoryOptimisticStore<u64>,
    epoch_local_committed: InMemoryOptimisticStore<u64>,
) {
    let x = ObjId { id: 0 };
    let task = move |view: &mut Reader| -> (out: Output)
        ensures
            final(view).reads().len() == old(view).reads().len() + 1,
            final(view).reads().last() == x,
            out.0 == old(view).values().get(x),
            out.1@ == seq![(x, 7u64)],
        {
            let value = view.get(x);
            let mut writes = Vec::new();
            writes.push((x, 7));
            (value, writes)
        };
    let ghost semantics = |values: IMap<ObjId, u64>| overwrite(values, x);
    assert forall|view: &mut Reader, out: Output| #[trigger]
        task.ensures((view,), out) && view.reads().len() == 0 implies reads_determine_output(
        semantics,
        view.values(),
        read_set(final(view).reads()),
    ) by {
        let reads = read_set(final(view).reads());
        assert forall|other: IMap<ObjId, u64>| #[trigger]
            values_agree_on(view.values(), other, reads) implies semantics(view.values())
            == semantics(other) by {
            assert(reads.contains(x));
        }
    }
    // Run the task twice: the second invocation must read the first one's write.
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
            output.lemma_serial_results(input, initial, seq![semantics, semantics]);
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
    let write = TaskTrace { reads: seq![], writes: seq![(x, 7u64)] };
    let stale = seq![write, TaskTrace { reads: seq![(x, initial.get(x))], writes: seq![] }];
    reveal_with_fuel(replay, 2);
    reveal_with_fuel(apply_writes, 2);
    assert(stale[1].reads[0] == (x, initial.get(x)));
    assert(!trace_ok(replay(initial, stale, 1), stale[1]));
    assert(!sequential(initial, stale));
    let fresh = TaskTrace { reads: seq![(x, Some(7u64))], writes: seq![] };
    lemma_append(initial, seq![], write);
    lemma_append(initial, seq![write], fresh);
    assert(sequential(initial, seq![write, fresh]));
    // A read observes the state before its own writes.
    let own = TaskTrace { reads: seq![(x, Some(7u64))], writes: seq![(x, 7u64)] };
    assert(replay(initial, seq![own], 0).get(x) != own.reads[0].1);
    assert(!sequential(initial, seq![own]));
}

/// For any callbacks, the sequential history shows the second task read the first task's write.
pub fn observed_write(
    pool: &TrustedPool,
    storage: InMemoryOptimisticStore<u64>,
    epoch_local_committed: InMemoryOptimisticStore<u64>,
) {
    let x = ObjId { id: 0 };
    let task = move |view: &mut Reader| -> (out: Output)
        ensures
            final(view).reads() == old(view).reads().push(x),
            out.0 == old(view).values().get(x),
            out.1@ == seq![(x, 7u64)],
        {
            let value = view.get(x);
            let mut writes = Vec::new();
            writes.push((x, 7));
            (value, writes)
        };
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
            // Instantiate `sequential` at T1: its read of x returned its result.
            let history = output.history();
            assert(trace_ok(replay(initial, history, 1), history[1]));
            assert(history[1].reads[0].1 == output.result_values()[1]);
            reveal_with_fuel(replay, 2);
            reveal_with_fuel(apply_writes, 2);
        }
        let results = output.results();
        assert(results@[1] == Some(7u64));
    }
}

#[cfg(reject_optimistic_precondition)]
pub fn rejected_callback(
    pool: &TrustedPool,
    storage: InMemoryOptimisticStore<u64>,
    epoch_local_committed: InMemoryOptimisticStore<u64>,
) {
    let mut tasks = Vec::new();
    tasks.push(
        |_view: &mut ReadView<InMemoryOptimisticStore<u64>>| -> ((), Vec<(ObjId, u64)>)
            requires
                false,
            { ((), Vec::new()) },
    );
    let mut epoch_local_committed = StoreHandle::new_optimistic(epoch_local_committed);
    epoch_local_committed.clear();
    let _ = run_epoch(
        StoreHandle::new_optimistic(storage),
        &mut epoch_local_committed,
        pool,
        tasks,
    );
}

} // verus!
