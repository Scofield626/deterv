//! Protocol vocabulary and the serial reference, as pure functions of the log.
use crate::framework::spec::sequential::{access_count, Transaction};
use crate::framework::spec::task::*;
use crate::framework::store::objs_of;
use crate::framework::types::{ObjId, INITIAL_VERSION};
use vstd::prelude::*;

verus! {

pub type ProxyId = nat;

/// An object's version: the initial version plus the number of transactions that declared it.
pub type Version = nat;

/// A copy of an object: a version and the value at it (`None`: the object is absent).
pub ghost struct ObjectCopy<V> {
    pub version: Version,
    pub value: Option<V>,
}

/// A log to run: the initial store state, the transactions in order, and each one's task.
#[verifier::reject_recursive_types(V)]
pub ghost struct Log<V, R> {
    pub initial: IMap<ObjId, V>,
    pub transactions: Seq<Transaction>,
    pub tasks: Seq<TaskSemantics<V, R>>,
}

impl<V, R> Log<V, R> {
    /// Each transaction has one task.
    pub open spec fn wf(self) -> bool {
        self.transactions.len() == self.tasks.len()
    }
}

/// Each transaction's output when the log runs serially from the initial state.
pub open spec fn serial_outputs<V, R>(log: Log<V, R>) -> Seq<TaskOutput<V, R>> {
    sequential_outputs(log.initial, log.tasks)
}

/// The store state after the first `n` transactions of the serial run.
pub open spec fn state_after<V, R>(log: Log<V, R>, n: nat) -> IMap<ObjId, V> {
    values_after(log.initial, serial_outputs(log).take(n as int))
}

/// `o`'s version after the first `n` transactions: each one that declares `o` advances it by one.
pub open spec fn version_after<V, R>(log: Log<V, R>, n: nat, o: ObjId) -> Version {
    INITIAL_VERSION as nat + access_count(log.transactions.take(n as int), o)
}

/// Every object's version after the first `n` transactions.
pub open spec fn versions_after<V, R>(log: Log<V, R>, n: nat) -> IMap<ObjId, Version> {
    IMap::total(|o: ObjId| version_after(log, n, o))
}

/// Transaction `i`'s input versions: its declared objects' versions before it.
pub open spec fn input_versions<V, R>(log: Log<V, R>, i: nat) -> IMap<ObjId, Version> {
    versions_after(log, i).restrict(log.transactions[i as int].access_set)
}

/// `o`'s copy after the first `n` transactions of the serial run.
pub open spec fn copy_after<V, R>(log: Log<V, R>, n: nat, o: ObjId) -> ObjectCopy<V> {
    ObjectCopy { version: version_after(log, n, o), value: state_after(log, n).get(o) }
}

/// On `state`, `task`'s output depends only on the objects in `access_set`, and it writes only
/// to them.
pub open spec fn respects_access<V, R>(
    task: TaskSemantics<V, R>,
    access_set: ISet<ObjId>,
    state: IMap<ObjId, V>,
) -> bool {
    &&& reads_determine_output(task, state, access_set)
    &&& objs_of(task(state).writes).subset_of(access_set)
}

/// Each of the first `n` transactions respects its access set in the serial run.
pub open spec fn prefix_respects_access<V, R>(log: Log<V, R>, n: nat) -> bool {
    forall|j: nat|
        j < n ==> respects_access(
            log.tasks[j as int],
            log.transactions[j as int].access_set,
            #[trigger] state_after(log, j),
        )
}

/// `copy` has `o`'s version after some log prefix, and that prefix's value if the prefix
/// respects its access sets.
pub open spec fn is_serial_copy<V, R>(log: Log<V, R>, o: ObjId, copy: ObjectCopy<V>) -> bool {
    exists|n: nat|
        {
            let serial = #[trigger] copy_after(log, n, o);
            &&& n <= log.transactions.len()
            &&& copy.version == serial.version
            &&& prefix_respects_access(log, n) ==> copy.value == serial.value
        }
}

} // verus!
