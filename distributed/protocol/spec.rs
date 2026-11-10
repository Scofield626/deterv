//! Protocol vocabulary and the serial reference, as pure functions of the run's constants.
use crate::framework::spec::task::*;
use crate::framework::store::objs_of;
use crate::framework::types::{ObjId, INITIAL_VERSION};
use vstd::prelude::*;

verus! {

pub type ProxyId = nat;

/// An object's version: the initial version plus the number of transactions that declared it.
pub type Version = nat;

/// One log entry: the task's semantics and its declared access set.
#[verifier::reject_recursive_types(V)]
pub ghost struct Transaction<V, R> {
    pub semantics: TaskSemantics<V, R>,
    pub access_set: ISet<ObjId>,
}

/// A copy of an object: a version and the value at it (`None`: the object is absent).
pub ghost struct ObjectCopy<V> {
    pub version: Version,
    pub value: Option<V>,
}

/// A run's fixed inputs: the initial store state and the log.
#[verifier::reject_recursive_types(V)]
pub ghost struct Constants<V, R> {
    pub initial: IMap<ObjId, V>,
    pub log: Seq<Transaction<V, R>>,
}

/// Each transaction's output when the log runs serially from the initial state.
pub open spec fn serial_outputs<V, R>(c: Constants<V, R>) -> Seq<TaskOutput<V, R>> {
    sequential_outputs(c.initial, c.log.map_values(|t: Transaction<V, R>| t.semantics))
}

/// The store state after the first `n` transactions of the serial run.
pub open spec fn state_after<V, R>(c: Constants<V, R>, n: nat) -> IMap<ObjId, V> {
    values_after(c.initial, serial_outputs(c).take(n as int))
}

/// `o`'s version after the first `n` transactions: each one that declares `o` advances it by one.
pub open spec fn version_after<V, R>(c: Constants<V, R>, n: nat, o: ObjId) -> Version
    decreases n,
{
    if n == 0 {
        INITIAL_VERSION as nat
    } else {
        let before = version_after(c, (n - 1) as nat, o);
        if c.log[n - 1].access_set.contains(o) {
            before + 1
        } else {
            before
        }
    }
}

/// Every object's version after the first `n` transactions.
pub open spec fn versions_after<V, R>(c: Constants<V, R>, n: nat) -> IMap<ObjId, Version> {
    IMap::total(|o: ObjId| version_after(c, n, o))
}

/// Transaction `i`'s input versions: its declared objects' versions before it.
pub open spec fn input_versions<V, R>(c: Constants<V, R>, i: nat) -> IMap<ObjId, Version> {
    versions_after(c, i).restrict(c.log[i as int].access_set)
}

/// `o`'s copy after the first `n` transactions of the serial run.
pub open spec fn copy_after<V, R>(c: Constants<V, R>, n: nat, o: ObjId) -> ObjectCopy<V> {
    ObjectCopy { version: version_after(c, n, o), value: state_after(c, n).get(o) }
}

/// On `state`, `t`'s output depends only on its declared objects, and it writes only to them.
pub open spec fn respects_access<V, R>(t: Transaction<V, R>, state: IMap<ObjId, V>) -> bool {
    &&& reads_determine_output(t.semantics, state, t.access_set)
    &&& objs_of((t.semantics)(state).writes).subset_of(t.access_set)
}

/// Each of the first `n` transactions respects its access set in the serial run.
pub open spec fn prefix_respects_access<V, R>(c: Constants<V, R>, n: nat) -> bool {
    forall|j: nat| j < n ==> respects_access(c.log[j as int], #[trigger] state_after(c, j))
}

/// `copy` has `o`'s version after some log prefix, and that prefix's value if the prefix
/// respects its access sets.
pub open spec fn is_serial_copy<V, R>(c: Constants<V, R>, o: ObjId, copy: ObjectCopy<V>) -> bool {
    exists|n: nat|
        {
            let serial = #[trigger] copy_after(c, n, o);
            &&& n <= c.log.len()
            &&& copy.version == serial.version
            &&& prefix_respects_access(c, n) ==> copy.value == serial.value
        }
}

} // verus!
