//! The coordinator and proxy states, the packets they exchange, and each host operation as a
//! guard and an effect: the host's next state, or the packet it sends.
use super::spec::*;
use crate::framework::spec::sequential::Transaction;
use crate::framework::spec::task::{apply_writes, TaskSemantics};
use crate::framework::types::{ObjId, INITIAL_VERSION};
use vstd::prelude::*;

verus! {

/// A proxy's index among the cluster's proxies.
pub type ProxyId = nat;

/// Transaction `index` and its task, forwarded to `proxy` with its input versions.
#[verifier::reject_recursive_types(V)]
pub ghost struct DistributedTxn<V, R> {
    pub proxy: ProxyId,
    pub index: nat,
    pub transaction: Transaction,
    pub task: TaskSemantics<V, R>,
    pub input_versions: IMap<ObjId, Version>,
}

/// Proxy `from` asks proxy `to` for `object` at `version`.
pub ghost struct Request {
    pub from: ProxyId,
    pub to: ProxyId,
    pub object: ObjId,
    pub version: Version,
}

/// A copy of `object` for proxy `to`.
pub ghost struct Reply<V> {
    pub to: ProxyId,
    pub object: ObjId,
    pub copy: ObjectCopy<V>,
}

/// The result of one execution of transaction `index`.
pub ghost struct ExecutionResult<R> {
    pub index: nat,
    pub result: R,
}

/// A packet sent by the coordinator (`DistributedTxn`) or by a proxy.
#[verifier::reject_recursive_types(V)]
pub ghost enum Packet<V, R> {
    DistributedTxn(DistributedTxn<V, R>),
    Request(Request),
    Reply(Reply<V>),
    Result(ExecutionResult<R>),
}

/// The coordinator: it assigns versions in log order and forwards transactions to proxies.
pub ghost struct Coordinator {
    /// The number of log entries with versions assigned.
    pub next: nat,
    /// `versions[o]`: the version the next transaction declaring `o` reads.
    pub versions: IMap<ObjId, Version>,
    /// `input_versions[i]`: the input versions assigned to transaction `i`.
    pub input_versions: Map<nat, IMap<ObjId, Version>>,
}

impl Coordinator {
    pub open spec fn init() -> Self {
        Coordinator {
            next: 0,
            versions: IMap::total(|o: ObjId| INITIAL_VERSION as nat),
            input_versions: Map::empty(),
        }
    }

    pub open spec fn can_assign_versions<V, R>(self, log: Log<V, R>) -> bool {
        self.next < log.transactions.len()
    }

    /// Give the next transaction its objects' current versions, and advance each of them.
    pub open spec fn assign_versions<V, R>(self, log: Log<V, R>) -> Self {
        let access_set = log.transactions[self.next as int].access_set;
        Coordinator {
            next: self.next + 1,
            versions: IMap::total(
                |o: ObjId|
                    if access_set.contains(o) {
                        self.versions[o] + 1
                    } else {
                        self.versions[o]
                    },
            ),
            input_versions: self.input_versions.insert(
                self.next,
                self.versions.restrict(access_set),
            ),
        }
    }

    pub open spec fn can_forward_txn(self, index: nat) -> bool {
        self.input_versions.contains_key(index)
    }

    /// The packet that sends transaction `index` to `proxy`.
    pub open spec fn forward_txn<V, R>(
        self,
        log: Log<V, R>,
        index: nat,
        proxy: ProxyId,
    ) -> DistributedTxn<V, R> {
        DistributedTxn {
            proxy,
            index,
            transaction: log.transactions[index as int],
            task: log.tasks[index as int],
            input_versions: self.input_versions[index],
        }
    }
}

/// A proxy: its copy of every object, and the values it has read for transactions.
pub ghost struct Proxy<V> {
    /// This proxy's copy of each object.
    pub store: IMap<ObjId, ObjectCopy<V>>,
    /// `(i, o, x)`: this proxy has read value `x` of `o` at transaction `i`'s input version.
    pub reads: Set<(nat, ObjId, Option<V>)>,
}

impl<V> Proxy<V> {
    /// Every object's initial copy, and no reads.
    pub open spec fn init<R>(log: Log<V, R>) -> Self {
        Proxy {
            store: IMap::total(
                |o: ObjId|
                    ObjectCopy { version: INITIAL_VERSION as nat, value: log.initial.get(o) },
            ),
            reads: Set::empty(),
        }
    }

    pub open spec fn can_handle_request(self, request: Request) -> bool {
        self.store[request.object].version == request.version
    }

    /// The reply carrying this proxy's copy of the requested object.
    pub open spec fn handle_request(self, request: Request) -> Reply<V> {
        Reply { to: request.from, object: request.object, copy: self.store[request.object] }
    }

    /// Store the received copy, whatever copy is stored now.
    pub open spec fn handle_reply(self, reply: Reply<V>) -> Self {
        Proxy { store: self.store.insert(reply.object, reply.copy), ..self }
    }

    pub open spec fn can_read_input<R>(self, txn: DistributedTxn<V, R>, object: ObjId) -> bool {
        &&& txn.transaction.access_set.contains(object)
        &&& self.store[object].version == txn.input_versions[object]
    }

    /// Record the value of this proxy's copy of `object` as read for `txn`.
    pub open spec fn read_input<R>(self, txn: DistributedTxn<V, R>, object: ObjId) -> Self {
        Proxy { reads: self.reads.insert((txn.index, object, self.store[object].value)), ..self }
    }

    /// This proxy has read, for `txn`, the value `inputs` holds for each object `txn` declares.
    pub open spec fn has_read_inputs<R>(
        self,
        txn: DistributedTxn<V, R>,
        inputs: IMap<ObjId, V>,
    ) -> bool {
        forall|o: ObjId| #[trigger]
            txn.transaction.access_set.contains(o) ==> self.reads.contains(
                (txn.index, o, inputs.get(o)),
            )
    }

    pub open spec fn can_write_output<R>(
        self,
        txn: DistributedTxn<V, R>,
        inputs: IMap<ObjId, V>,
        object: ObjId,
    ) -> bool {
        self.has_read_inputs(txn, inputs) && txn.transaction.access_set.contains(object)
    }

    /// Store `object` at its next version, with the value `txn` leaves in it on `inputs`,
    /// whatever copy is stored now.
    pub open spec fn write_output<R>(
        self,
        txn: DistributedTxn<V, R>,
        inputs: IMap<ObjId, V>,
        object: ObjId,
    ) -> Self {
        let writes = (txn.task)(inputs).writes;
        let copy = ObjectCopy {
            version: txn.input_versions[object] + 1,
            value: apply_writes(inputs, writes).get(object),
        };
        Proxy { store: self.store.insert(object, copy), ..self }
    }

    pub open spec fn can_send_result<R>(
        self,
        txn: DistributedTxn<V, R>,
        inputs: IMap<ObjId, V>,
    ) -> bool {
        self.has_read_inputs(txn, inputs) && respects_access(
            txn.task,
            txn.transaction.access_set,
            inputs,
        )
    }

    /// `txn`'s result on `inputs`.
    pub open spec fn send_result<R>(
        txn: DistributedTxn<V, R>,
        inputs: IMap<ObjId, V>,
    ) -> ExecutionResult<R> {
        ExecutionResult { index: txn.index, result: (txn.task)(inputs).result }
    }
}

} // verus!
