//! The public epoch theorem is available to verified callers, including empty footprints and reused storage.
#[path = "../../framework/mod.rs"]
pub mod framework;
#[path = "../../verified_optimistic_rt/mod.rs"]
pub mod verified_optimistic_rt;
#[path = "../../verified_rt/mod.rs"]
pub mod verified_rt;

use framework::spec::sequential::sequential_execution;
use framework::spec::task::*;
use framework::store::{write_data_objs, StoreHandle};
use framework::types::*;
use verified_optimistic_rt::{run_epoch, InMemoryOptimisticStore, ReadView};
use verified_rt::TrustedPool;
use vstd::prelude::*;

verus! {

pub fn completion_contract(
    pool: &TrustedPool,
    storage: InMemoryOptimisticStore<u64>,
    epoch_local_committed: InMemoryOptimisticStore<u64>,
    count: usize,
    reads_object: bool,
)
    requires
        count < MAX_VERSION - INITIAL_VERSION,
{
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
    let ghost initial = store.values();
    match run_epoch(store, &mut epoch_local_committed, pool, tasks) {
        Ok(output) => {
            assert(output.completed(input, initial));
            assert(output.result_values().len() == count);
            assert(output.log().len() == count);
            assert(output.final_state() == sequential_execution(output.log()));
            assert(output.storage_versions() == output.final_state().object_versions);
            assert(epoch_local_committed.versions() == IMap::<ObjId, SeqNum>::empty());
            assert forall|j: int| 0 <= j < count implies #[trigger] output.log()[j].task_id
                == j by {};
        },
        Err(_) => {},
    }
}

/// Verified callers can reuse storage after clearing its versions.
/// They can reuse the epoch-local committed store as is.
pub fn chained_epochs(
    pool: &TrustedPool,
    storage: InMemoryOptimisticStore<u64>,
    epoch_local_committed: InMemoryOptimisticStore<u64>,
) {
    let task = |view: &mut ReadView<InMemoryOptimisticStore<u64>>| -> (
        Option<u64>,
        Vec<(ObjId, u64)>,
    )
        { (view.get(ObjId { id: 0 }), Vec::new()) };
    let mut tasks = Vec::new();
    tasks.push(task);
    let mut epoch_local_committed = StoreHandle::new_optimistic(epoch_local_committed);
    if let Ok(output) = run_epoch(
        StoreHandle::new_optimistic(storage),
        &mut epoch_local_committed,
        pool,
        tasks,
    ) {
        let mut store = output.into_store();
        if !cfg!(reject_uncleared_versions) {
            store.clear_versions();
        }
        let mut tasks = Vec::new();
        tasks.push(task);
        let _ = run_epoch(store, &mut epoch_local_committed, pool, tasks);
    }
}

type St = InMemoryOptimisticStore<u64>;

type Reader<'a> = ReadView<'a, St>;

type Output = (Option<u64>, Vec<(ObjId, u64)>);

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
            final(view).reads().last().0 == x,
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
        write_data_objs(final(view).reads()),
    ) by {
        let reads = write_data_objs(final(view).reads());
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
    let _ = run_epoch(
        StoreHandle::new_optimistic(storage),
        &mut epoch_local_committed,
        pool,
        tasks,
    );
}

} // verus!
