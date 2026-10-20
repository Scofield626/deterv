//! The public epoch theorem is available to verified callers, including empty footprints and reused storage.
#[path = "../../framework/mod.rs"]
pub mod framework;
#[path = "../../verified_optimistic_rt/mod.rs"]
pub mod verified_optimistic_rt;
#[path = "../../verified_rt/mod.rs"]
pub mod verified_rt;

use framework::spec::sequential::sequential_execution;
use framework::store::StoreHandle;
use framework::types::*;
use verified_optimistic_rt::{
    agrees_on_reads, fresh_invocation, read_deterministic, run_epoch, serial_run, InMemoryVersionedStore,
    ReadView,
};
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
    let task = move |view: &mut ReadView<InMemoryVersionedStore<u64>>| -> (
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
    let task = |view: &mut ReadView<InMemoryVersionedStore<u64>>| -> (Option<u64>, Vec<(ObjId, u64)>)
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

type St = InMemoryVersionedStore<u64>;

type Reader<'a> = ReadView<'a, St>;

type Output = (Option<u64>, Vec<(ObjId, u64)>);

/// A callback whose output depends only on its reads gets the serial-results theorem.
pub fn serial_results(pool: &TrustedPool, storage: InMemoryVersionedStore<u64>) {
    let x = ObjId { id: 0 };
    let task = move |view: &mut Reader| -> (out: Output)
        ensures
            final(view).reads().len() == old(view).reads().len() + 1,
            final(view).reads().last().0 == x,
            out.0 == old(view).values().get(x),
            out.1@ == Seq::<(ObjId, u64)>::empty(),
        { (view.get(x), Vec::new()) };
    assert forall|v1: &mut Reader, o1: Output, v2: &mut Reader, o2: Output|
        task.ensures((v1,), o1) && task.ensures((v2,), o2) && v1.reads().len() == 0
            && agrees_on_reads(v1, v2.values()) implies o1.0 == o2.0 && o1.1@ == o2.1@ by {
        assert(final(v1).reads()[0].0 == x);
    }
    assert(read_deterministic::<St, _, _>(task));
    let mut tasks = Vec::new();
    tasks.push(task);
    tasks.push(task);
    let ghost input = tasks@;
    let store = StoreHandle::new_versioned(storage);
    let ghost initial = store.values();
    if let Ok(output) = run_epoch(store, pool, tasks) {
        let results = output.results();
        // Any serial run pins the first result to the epoch-start value of x.
        assert forall|outputs: Seq<(Option<u64>, Seq<(ObjId, u64)>)>|
            #[trigger] serial_run::<St, _, _>(input, initial, outputs) implies results@[0]
            == initial.get(x) by {
            assert(outputs.take(0) =~= Seq::<(Option<u64>, Seq<(ObjId, u64)>)>::empty());
            assert(fresh_invocation::<St, _, _>(task, initial, outputs[0]));
            let (v, o) = choose|v: &mut Reader, o: Output|
                #[trigger] task.ensures((v,), o) && v.values() == initial && o.0 == outputs[0].0;
        }
    }
}

#[cfg(reject_optimistic_precondition)]
pub fn rejected_callback(pool: &TrustedPool, storage: InMemoryVersionedStore<u64>) {
    let mut tasks = Vec::new();
    tasks.push(
        |_view: &mut ReadView<InMemoryVersionedStore<u64>>| -> ((), Vec<(ObjId, u64)>)
            requires
                false,
            { ((), Vec::new()) },
    );
    let _ = run_epoch(StoreHandle::new_versioned(storage), pool, tasks);
}

} // verus!
