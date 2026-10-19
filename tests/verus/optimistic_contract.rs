//! The public epoch theorem is available to verified callers, including empty footprints and reused storage.
#[path = "../verified_runtime/copy_task.rs"]
mod copy_task;
#[path = "../../framework/mod.rs"]
pub mod framework;
#[path = "../../verified_optimistic_rt/mod.rs"]
pub mod verified_optimistic_rt;
#[path = "../../verified_rt/mod.rs"]
pub mod verified_rt;

use framework::spec::sequential::sequential_execution;
use framework::store::StoreHandle;
use framework::types::*;
use verified_optimistic_rt::{run_epoch, InMemoryVersionedStore, ReadView};
use verified_rt::TrustedPool;
use vstd::prelude::*;

verus! {

pub fn completion_contract(
    pool: &TrustedPool,
    storage: InMemoryVersionedStore<u64>,
    count: usize,
    reads_object: bool,
)
    requires
        count < MAX_VERSION - INITIAL_VERSION,
{
    let task = move |view: &ReadView<InMemoryVersionedStore<u64>>| -> (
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
    let store = StoreHandle::new_versioned(storage);
    let ghost initial = store.values();
    match run_epoch(store, pool, tasks) {
        Ok(output) => {
            assert(output.completed(input, initial));
            assert(output.result_values().len() == count);
            assert(output.log().len() == count);
            assert(output.final_state() == sequential_execution(output.log()));
            assert(output.storage_versions() == output.final_state().object_versions);
            assert forall|j: int| 0 <= j < count implies #[trigger] output.log()[j].task_id
                == j by {};
        },
        Err(_) => {},
    }
}

/// Verified callers can reuse storage after clearing its versions.
pub fn chained_epochs(pool: &TrustedPool, storage: InMemoryVersionedStore<u64>) {
    let task = |view: &ReadView<InMemoryVersionedStore<u64>>| -> (Option<u64>, Vec<(ObjId, u64)>)
        { (view.get(ObjId { id: 0 }), Vec::new()) };
    let mut tasks = Vec::new();
    tasks.push(task);
    if let Ok(output) = run_epoch(StoreHandle::new_versioned(storage), pool, tasks) {
        let mut store = output.into_store();
        if !cfg!(reject_uncleared_versions) {
            store.clear_versions();
        }
        let mut tasks = Vec::new();
        tasks.push(task);
        let _ = run_epoch(store, pool, tasks);
    }
}

#[cfg(reject_optimistic_precondition)]
pub fn rejected_callback(pool: &TrustedPool, storage: InMemoryVersionedStore<u64>) {
    let mut tasks = Vec::new();
    tasks.push(
        |_view: &ReadView<InMemoryVersionedStore<u64>>| -> ((), Vec<(ObjId, u64)>)
            requires
                false,
            { ((), Vec::new()) },
    );
    let _ = run_epoch(StoreHandle::new_versioned(storage), pool, tasks);
}

} // verus!
