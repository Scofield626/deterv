//! Protocol vocabulary: the log, object copies and their versions, and each transaction's
//! execution record, in the framework's terms.
use crate::framework::spec::sequential::{access_count, Transaction};
use crate::framework::spec::task::*;
use crate::framework::store::objs_of;
use crate::framework::types::{ObjId, INITIAL_VERSION};
use vstd::prelude::*;

verus! {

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

/// The record of transaction `i` running on `inputs`: it reads the objects it declares.
pub open spec fn execution<V, R>(log: Log<V, R>, i: nat, inputs: IMap<ObjId, V>) -> TaskExecution<
    V,
    R,
> {
    TaskExecution {
        inputs,
        reads: log.transactions[i as int].access_set,
        output: (log.tasks[i as int])(inputs),
    }
}

/// The records of the first `n` transactions, where `executed[i]` is what transaction `i` ran on.
pub open spec fn executions<V, R>(
    log: Log<V, R>,
    executed: Map<nat, IMap<ObjId, V>>,
    n: nat,
) -> Seq<TaskExecution<V, R>> {
    Seq::new(n, |i: int| execution(log, i as nat, executed[i as nat]))
}

/// The copy of `o` that transaction `i` writes when it runs on `inputs`.
pub open spec fn output_copy<V, R>(
    log: Log<V, R>,
    i: nat,
    inputs: IMap<ObjId, V>,
    o: ObjId,
) -> ObjectCopy<V> {
    ObjectCopy {
        version: version_after(log, i, o) + 1,
        value: apply_writes(inputs, (log.tasks[i as int])(inputs).writes).get(o),
    }
}

/// `o`'s copy before the first transaction.
pub open spec fn initial_copy<V, R>(log: Log<V, R>, o: ObjId) -> ObjectCopy<V> {
    ObjectCopy { version: INITIAL_VERSION as nat, value: log.initial.get(o) }
}

/// Transaction `i` is recorded, declares `o`, and wrote `copy`.
pub open spec fn wrote_copy<V, R>(
    log: Log<V, R>,
    executed: Map<nat, IMap<ObjId, V>>,
    i: nat,
    o: ObjId,
    copy: ObjectCopy<V>,
) -> bool {
    &&& executed.contains_key(i)
    &&& log.transactions[i as int].access_set.contains(o)
    &&& copy == output_copy(log, i, executed[i], o)
}

/// `copy` is `o`'s initial copy, or the copy a recorded transaction wrote.
pub open spec fn is_written_copy<V, R>(
    log: Log<V, R>,
    executed: Map<nat, IMap<ObjId, V>>,
    o: ObjId,
    copy: ObjectCopy<V>,
) -> bool {
    ||| copy == initial_copy(log, o)
    ||| exists|i: nat| #[trigger] wrote_copy(log, executed, i, o, copy)
}

/// Each recorded transaction is in the log and respects its access set on its inputs, and each
/// input is a written copy at its input version.
pub open spec fn executed_ok<V, R>(log: Log<V, R>, executed: Map<nat, IMap<ObjId, V>>) -> bool {
    forall|i: nat| #[trigger]
        executed.contains_key(i) ==> {
            let access_set = log.transactions[i as int].access_set;
            &&& i < log.transactions.len()
            &&& respects_access(log.tasks[i as int], access_set, executed[i])
            &&& forall|o: ObjId| #[trigger]
                access_set.contains(o) ==> is_written_copy(
                    log,
                    executed,
                    o,
                    ObjectCopy { version: version_after(log, i, o), value: executed[i].get(o) },
                )
        }
}

} // verus!
