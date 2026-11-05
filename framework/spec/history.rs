//! Sequential transaction histories over object values, independent of a runtime.
//! The definitions follow `docs/tutorial/sequential_exec.rs`, replayed from `initial` values.
#![cfg_attr(verus_keep_ghost, verus::trusted)]
use crate::framework::spec::task::apply_writes;
use crate::framework::types::ObjId;
use vstd::prelude::*;

verus! {

/// One transaction as the tutorial's ops: its reads with their observed values, then its writes.
/// Reads may precede all writes because a transaction never observes its own buffered writes.
pub struct Txn<V> {
    pub reads: Seq<(ObjId, Option<V>)>,
    pub writes: Seq<(ObjId, V)>,
}

/// Every read observed its object's value in `state`, the state before the transaction.
pub open spec fn txn_ok<V>(state: IMap<ObjId, V>, t: Txn<V>) -> bool {
    forall|i: int|
        #![trigger t.reads[i]]
        0 <= i < t.reads.len() ==> state.get(t.reads[i].0) == t.reads[i].1
}

/// Values after the first `n` transactions of `log`, applied in order to `initial`.
pub open spec fn replay<V>(initial: IMap<ObjId, V>, log: Seq<Txn<V>>, n: int) -> IMap<ObjId, V>
    decreases n,
{
    if n <= 0 {
        initial
    } else {
        apply_writes(replay(initial, log, n - 1), log[n - 1].writes)
    }
}

/// Every transaction observed the values that the transactions before it left.
pub open spec fn sequential<V>(initial: IMap<ObjId, V>, log: Seq<Txn<V>>) -> bool {
    forall|i: int| 0 <= i < log.len() ==> txn_ok(#[trigger] replay(initial, log, i), log[i])
}

} // verus!
