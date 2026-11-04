//! The public epoch theorem is available to verified callers, including empty footprints and reused storage.
#[path = "../../framework/mod.rs"]
pub mod framework;
#[path = "../../verified_optimistic_rt/mod.rs"]
pub mod verified_optimistic_rt;
#[path = "../../verified_rt/mod.rs"]
pub mod verified_rt;

use framework::spec::task::*;
use framework::store::{CommitStore, Optimistic, StoreHandle};
use framework::types::*;
use verified_optimistic_rt::{
    does_not_panic, run_epoch, run_epoch_to_completion, EpochOutput, InMemoryOptimisticStore,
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

    open spec fn semantics(&self) -> TaskSemantics<u64, Option<u64>> {
        |values| probe(values, self.read, self.write)
    }

    fn run<View: TaskView<Value = u64>>(&self, view: &mut View) -> (out: (
        Option<u64>,
        Vec<(ObjId, u64)>,
    )) {
        let result = match self.read {
            Some(x) => {
                let value = view.get(x);
                // The last read is `x`, so the read set covers it.
                assert(read_set(view.reads()).contains(view.reads().last()));
                value
            },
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
            0 <= j < tasks.len() && !cfg!(reject_optimistic_callback_success) ==> does_not_panic(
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

/// One task value runs in both runtimes, and both results follow its specification.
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
    assert(handle.result() == task.semantics()(inputs).result);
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
        assert(output.result_values()[0] == task.semantics()(initial).result);
    }
}

/// A task cannot declare a precondition for a runtime to establish.
#[cfg(reject_task_precondition)]
pub struct Unrunnable;

#[cfg(reject_task_precondition)]
impl Task<u64> for Unrunnable {
    type Output = ();

    open spec fn semantics(&self) -> TaskSemantics<u64, ()> {
        |_values| TaskOutput { result: (), writes: seq![] }
    }

    fn run<View: TaskView<Value = u64>>(&self, view: &mut View) -> (out: ((), Vec<(ObjId, u64)>))
        requires
            false,
    {
        ((), Vec::new())
    }
}

} // verus!
