//! A fixed consensus log names immutable values; placement and signals do not name them.
use crate::framework::spec::sequential::{access_count, Transaction};
use crate::framework::spec::task::*;
use crate::framework::store::objs_of;
use crate::framework::types::{ObjId, INITIAL_VERSION};
use vstd::prelude::*;

verus! {

#[verifier::reject_recursive_types(V)]
pub ghost struct Log<V, R> {
    pub initial: IMap<ObjId, V>,
    pub transactions: Seq<Transaction>,
    pub tasks: Seq<TaskSemantics<V, R>>,
}

/// The sequential state after a prefix of G.
pub open spec fn state<V, R>(log: Log<V, R>, n: int) -> IMap<ObjId, V> {
    values_after(log.initial, sequential_outputs(log.initial, log.tasks.take(n)))
}

/// Per-object +1, as in deterv. Version labels are not consensus indices.
pub open spec fn version<V, R>(log: Log<V, R>, n: int, object: ObjId) -> nat {
    INITIAL_VERSION as nat + access_count(log.transactions.take(n), object)
}

pub open spec fn log_wf<V, R>(log: Log<V, R>) -> bool {
    &&& log.transactions.len() == log.tasks.len()
    &&& forall|i: int|
        0 <= i < log.tasks.len() ==> objs_of(
            #[trigger] log.tasks[i](state(log, i)).writes,
        ).subset_of(log.transactions[i].access_set)
}

/// A partial naming function: not every natural-number version occurs in G.
pub open spec fn known_version<V, R>(log: Log<V, R>, object: ObjId, v: nat) -> bool {
    exists|n: int| 0 <= n <= log.tasks.len() && version(log, n, object) == v
}

pub open spec fn value<V, R>(log: Log<V, R>, object: ObjId, v: nat) -> Option<V> {
    let n = choose|n: int| 0 <= n <= log.tasks.len() && version(log, n, object) == v;
    state(log, n).get(object)
}

pub ghost struct Copy<V> {
    pub version: nat,
    pub value: Option<V>,
}

pub open spec fn fact<V, R>(log: Log<V, R>, object: ObjId, copy: Copy<V>) -> bool {
    &&& known_version(log, object, copy.version)
    &&& copy.value == value(log, object, copy.version)
}

/// The key carries the object's identity, as it does in the Rust wire map.
pub open spec fn store_inv<V, R>(log: Log<V, R>, store: Map<ObjId, Copy<V>>) -> bool {
    forall|object: ObjId| #[trigger] store.contains_key(object) ==> fact(log, object, store[object])
}

/// Same predicate for memory and messages; no ownership resource crosses the network.
pub open spec fn reply_fact<V, R>(log: Log<V, R>, reply: Map<ObjId, Copy<V>>) -> bool {
    store_inv(log, reply)
}

pub open spec fn export<V>(store: Map<ObjId, Copy<V>>, requested: Map<ObjId, nat>) -> Map<
    ObjId,
    Copy<V>,
> {
    store.restrict(
        store.dom().filter(
            |o: ObjId| requested.contains_key(o) && store[o].version == requested[o],
        ),
    )
}

/// The existing handler overwrites its slot unconditionally. Preserve that
/// behavior in the model; value facts alone do not imply monotonic storage.
pub open spec fn install<V>(store: Map<ObjId, Copy<V>>, o: ObjId, copy: Copy<V>) -> Map<
    ObjId,
    Copy<V>,
> {
    store.insert(o, copy)
}

} // verus!
