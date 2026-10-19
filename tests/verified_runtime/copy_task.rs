//! A verified copy task connected to the result and stored values of a one-task epoch.
use crate::framework::store::{apply_writes, StoreHandle, Versioned};
use crate::framework::types::ObjId;
use crate::verified_optimistic_rt::{run_epoch, InMemoryVersionedStore, ReadView};
use crate::verified_rt::TrustedPool;
use vstd::prelude::*;

verus! {

pub open spec fn copied_value(values: IMap<ObjId, u64>, source: ObjId) -> u64 {
    match values.get(source) {
        Some(value) => value,
        None => 0,
    }
}

fn copy(view: &ReadView<InMemoryVersionedStore<u64>>, source: ObjId, destination: ObjId) -> (output:
    (u64, Vec<(ObjId, u64)>))
    ensures
        output.0 == copied_value(view.values(), source),
        output.1@ == seq![(destination, output.0)],
{
    let value = match view.get(source) {
        Some(value) => value,
        None => 0,
    };
    let mut writes = Vec::new();
    writes.push((destination, value));
    (value, writes)
}

/// Success preserves other keys and returns the value written to the destination.
pub fn copy_epoch(
    store: StoreHandle<InMemoryVersionedStore<u64>, Versioned>,
    pool: &TrustedPool,
    source: ObjId,
    destination: ObjId,
) -> (out: Result<(StoreHandle<InMemoryVersionedStore<u64>, Versioned>, u64), String>)
    requires
        store.versions() == IMap::empty(),
    ensures
        out is Ok ==> {
            let value = copied_value(store.values(), source);
            &&& out->Ok_0.1 == value
            &&& out->Ok_0.0.values() == store.values().insert(destination, value)
        },
{
    let task = move |view: &ReadView<InMemoryVersionedStore<u64>>| -> (output: (
        u64,
        Vec<(ObjId, u64)>,
    ))
        ensures
            output.0 == copied_value(view.values(), source),
            output.1@ == seq![(destination, output.0)],
        { copy(view, source, destination) };
    let mut tasks = Vec::new();
    tasks.push(task);
    let ghost initial = store.values();
    let output = match run_epoch(store, pool, tasks) {
        Ok(output) => output,
        Err(error) => return Err(error),
    };
    proof {
        output.single_task_output(task, initial);
        reveal_with_fuel(apply_writes, 2);
    }
    let (store, results) = output.into_parts();
    let value = results[0];
    Ok((store, value))
}

} // verus!
