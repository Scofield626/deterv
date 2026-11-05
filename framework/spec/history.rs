//! Sequential histories of traced tasks over object values, independent of a runtime.
#![cfg_attr(verus_keep_ghost, verus::trusted)]
use crate::framework::spec::task::apply_writes;
use crate::framework::types::ObjId;
use vstd::prelude::*;

verus! {

/// One task call: its reads with their observed values, then its writes.
/// All reads precede the writes, because a call never observes its own buffered writes.
pub struct TracedTask<V> {
    pub reads: Seq<(ObjId, Option<V>)>,
    pub writes: Seq<(ObjId, V)>,
}

/// Every read observed its object's value in `state`, the state before the call.
pub open spec fn traced_task_ok<V>(state: IMap<ObjId, V>, t: TracedTask<V>) -> bool {
    forall|i: int|
        #![trigger t.reads[i]]
        0 <= i < t.reads.len() ==> state.get(t.reads[i].0) == t.reads[i].1
}

/// Values after the first `n` traces of `log`, applied in order to `initial`.
pub open spec fn replay<V>(initial: IMap<ObjId, V>, log: Seq<TracedTask<V>>, n: int) -> IMap<
    ObjId,
    V,
>
    decreases n,
{
    if n <= 0 {
        initial
    } else {
        apply_writes(replay(initial, log, n - 1), log[n - 1].writes)
    }
}

/// Every trace observed the values that the traces before it left.
pub open spec fn sequential<V>(initial: IMap<ObjId, V>, log: Seq<TracedTask<V>>) -> bool {
    forall|i: int| 0 <= i < log.len() ==> traced_task_ok(#[trigger] replay(initial, log, i), log[i])
}

} // verus!
