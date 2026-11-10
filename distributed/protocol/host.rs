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

/// Transaction `index` and its task, forwarded to `proxy` with its input versions and, for each
/// input another proxy will hold, that proxy.
#[verifier::reject_recursive_types(V)]
pub ghost struct DistributedTxn<V, R> {
    pub proxy: ProxyId,
    pub index: nat,
    pub transaction: Transaction,
    pub task: TaskSemantics<V, R>,
    pub input_versions: IMap<ObjId, Version>,
    pub sources: IMap<ObjId, Option<ProxyId>>,
}

impl<V, R> DistributedTxn<V, R> {
    /// Log entry `index`, with its task and its serial input versions.
    pub open spec fn is_log_entry(self, log: Log<V, R>) -> bool {
        &&& self.index < log.transactions.len()
        &&& self.transaction == log.transactions[self.index as int]
        &&& self.task == log.tasks[self.index as int]
        &&& self.input_versions == input_versions(log, self.index)
    }
}

/// Proxy `from` asks proxy `to` for `object` at `version`.
pub ghost struct Request {
    pub from: ProxyId,
    pub to: ProxyId,
    pub object: ObjId,
    pub version: Version,
}

/// `object` at the version the replying proxy holds, for proxy `to`.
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

impl<R> ExecutionResult<R> {
    /// Its index `i` is in the log. If the transactions before `i` respect their access sets,
    /// so does `i`, and this is `i`'s result in the serial run.
    pub open spec fn is_serial<V>(self, log: Log<V, R>) -> bool {
        &&& self.index < log.transactions.len()
        &&& prefix_respects_access(log, self.index) ==> {
            &&& prefix_respects_access(log, self.index + 1)
            &&& self.result == serial_outputs(log)[self.index as int].result
        }
    }
}

/// A packet sent by the coordinator (`Txn`) or by a proxy.
#[verifier::reject_recursive_types(V)]
pub ghost enum Packet<V, R> {
    Txn(DistributedTxn<V, R>),
    Request(Request),
    Reply(Reply<V>),
    Result(ExecutionResult<R>),
}

/// The coordinator: it assigns versions in log order, and forwards a transaction once the
/// producers of its inputs are forwarded.
pub ghost struct Coordinator {
    /// The number of transactions with assigned versions.
    pub next: nat,
    /// `versions[o]`: the version the next transaction declaring `o` reads.
    pub versions: IMap<ObjId, Version>,
    /// `input_versions[i]`: the versions assigned to transaction `i`'s inputs.
    pub input_versions: Map<nat, IMap<ObjId, Version>>,
    /// `owner[(o, v)]`: the proxy that will hold `o` at version `v`.
    pub owner: IMap<(ObjId, Version), Option<ProxyId>>,
}

impl Coordinator {
    pub open spec fn init() -> Self {
        Coordinator {
            next: 0,
            versions: IMap::total(|o: ObjId| INITIAL_VERSION as nat),
            input_versions: Map::empty(),
            owner: IMap::total(|ov: (ObjId, Version)| None),
        }
    }

    pub open spec fn can_assign_versions<V, R>(self, log: Log<V, R>) -> bool {
        self.next < log.transactions.len()
    }

    /// Assign the next transaction its inputs' versions, and advance each of them.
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
            ..self
        }
    }

    /// Transaction `index` has its versions, and each input above the initial version has an
    /// owner: its producer is forwarded.
    pub open spec fn can_forward_txn<V, R>(self, log: Log<V, R>, index: nat) -> bool {
        &&& self.input_versions.contains_key(index)
        &&& forall|o: ObjId| #[trigger]
            log.transactions[index as int].access_set.contains(o) ==> {
                let version = self.input_versions[index][o];
                version == INITIAL_VERSION as nat || self.owner[(o, version)] is Some
            }
    }

    /// Transaction `index`, for `proxy`, with the owner of each input another proxy will hold.
    pub open spec fn forward_txn<V, R>(
        self,
        log: Log<V, R>,
        index: nat,
        proxy: ProxyId,
    ) -> DistributedTxn<V, R> {
        let (access_set, versions) = (
            log.transactions[index as int].access_set,
            self.input_versions[index],
        );
        DistributedTxn {
            proxy,
            index,
            transaction: log.transactions[index as int],
            task: log.tasks[index as int],
            input_versions: versions,
            sources: IMap::total(
                |o: ObjId|
                    match self.owner[(o, versions[o])] {
                        Some(q) if access_set.contains(o) && q != proxy => Some(q),
                        _ => None,
                    },
            ),
        }
    }

    /// Record `proxy` as the owner of the versions transaction `index` produces.
    pub open spec fn record_owner<V, R>(self, log: Log<V, R>, index: nat, proxy: ProxyId) -> Self {
        let (access_set, versions) = (
            log.transactions[index as int].access_set,
            self.input_versions[index],
        );
        Coordinator {
            owner: IMap::total(
                |ov: (ObjId, Version)|
                    if access_set.contains(ov.0) && ov.1 == versions[ov.0] + 1 {
                        Some(proxy)
                    } else {
                        self.owner[ov]
                    },
            ),
            ..self
        }
    }
}

/// A proxy: one version of each object, the versions it has signalled ready, and the
/// transactions and requests that wait for them.
#[verifier::reject_recursive_types(V)]
pub ghost struct Proxy<V, R> {
    pub store: IMap<ObjId, ObjectCopy<V>>,
    /// `(o, v)`: this proxy has produced or received `o` at version `v`.
    pub ready: ISet<(ObjId, Version)>,
    /// Received transactions, each waiting until its inputs are ready.
    pub txns: Set<DistributedTxn<V, R>>,
    /// Received requests, each waiting until its version is ready.
    pub requests: Set<Request>,
}

impl<V, R> Proxy<V, R> {
    /// Every object at its initial version, ready.
    pub open spec fn init(log: Log<V, R>) -> Self {
        Proxy {
            store: IMap::total(
                |o: ObjId|
                    ObjectCopy { version: INITIAL_VERSION as nat, value: log.initial.get(o) },
            ),
            ready: ISet::new(|ov: (ObjId, Version)| ov.1 == INITIAL_VERSION as nat),
            txns: Set::empty(),
            requests: Set::empty(),
        }
    }

    /// Wait for `txn`'s inputs.
    pub open spec fn handle_txn(self, txn: DistributedTxn<V, R>) -> Self {
        Proxy { txns: self.txns.insert(txn), ..self }
    }

    /// `txn` waits here and names another proxy as the source of `object`.
    pub open spec fn can_send_request(self, txn: DistributedTxn<V, R>, object: ObjId) -> bool {
        &&& self.txns.contains(txn)
        &&& txn.transaction.access_set.contains(object)
        &&& txn.sources[object] is Some
    }

    /// The request for `object` from `txn`'s source of it.
    pub open spec fn request(txn: DistributedTxn<V, R>, object: ObjId) -> Request {
        Request {
            from: txn.proxy,
            to: txn.sources[object].unwrap(),
            object,
            version: txn.input_versions[object],
        }
    }

    /// Wait until `request`'s version is ready.
    pub open spec fn handle_request(self, request: Request) -> Self {
        Proxy { requests: self.requests.insert(request), ..self }
    }

    pub open spec fn can_reply(self, request: Request) -> bool {
        &&& self.requests.contains(request)
        &&& self.ready.contains((request.object, request.version))
        &&& self.store[request.object].version == request.version
    }

    /// The reply to `request`: this proxy's `request.object`.
    pub open spec fn reply(self, request: Request) -> Reply<V> {
        Reply { to: request.from, object: request.object, copy: self.store[request.object] }
    }

    /// Stop waiting on `request`.
    pub open spec fn send_reply(self, request: Request) -> Self {
        Proxy { requests: self.requests.remove(request), ..self }
    }

    /// Update `reply.object` to the received version, and signal it ready.
    pub open spec fn handle_reply(self, reply: Reply<V>) -> Self {
        Proxy {
            store: self.store.insert(reply.object, reply.copy),
            ready: self.ready.insert((reply.object, reply.copy.version)),
            ..self
        }
    }

    /// Each object `txn` declares is ready and at its input version, with the value in `inputs`,
    /// and `txn` keeps to its access set on `inputs`.
    pub open spec fn can_execute(self, txn: DistributedTxn<V, R>, inputs: IMap<ObjId, V>) -> bool {
        &&& self.txns.contains(txn)
        &&& forall|o: ObjId| #[trigger]
            txn.transaction.access_set.contains(o) ==> {
                &&& self.ready.contains((o, txn.input_versions[o]))
                &&& self.store[o] == ObjectCopy {
                    version: txn.input_versions[o],
                    value: inputs.get(o),
                }
            }
        &&& respects_access(txn.task, txn.transaction.access_set, inputs)
    }

    /// Update each object `txn` declares to its next version, and signal it ready.
    pub open spec fn execute(self, txn: DistributedTxn<V, R>, inputs: IMap<ObjId, V>) -> Self {
        let (access_set, state) = (
            txn.transaction.access_set,
            apply_writes(inputs, (txn.task)(inputs).writes),
        );
        Proxy {
            store: IMap::total(
                |o: ObjId|
                    if access_set.contains(o) {
                        ObjectCopy { version: txn.input_versions[o] + 1, value: state.get(o) }
                    } else {
                        self.store[o]
                    },
            ),
            ready: self.ready + ISet::new(
                |ov: (ObjId, Version)|
                    access_set.contains(ov.0) && ov.1 == txn.input_versions[ov.0] + 1,
            ),
            txns: self.txns.remove(txn),
            ..self
        }
    }

    /// `txn`'s result on `inputs`.
    pub open spec fn result(txn: DistributedTxn<V, R>, inputs: IMap<ObjId, V>) -> ExecutionResult<
        R,
    > {
        ExecutionResult { index: txn.index, result: (txn.task)(inputs).result }
    }
}

} // verus!
