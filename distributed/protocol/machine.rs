//! The protocol as one state machine: a coordinator, proxies, and the packets they have sent.
//! Each transition is one atomic operation of one host. The coordinator assigns versions in log
//! order, and forwards a transaction once the producers of its inputs are forwarded. A proxy's
//! transaction waits until each input version is ready: produced by the proxy, or fetched from
//! the proxy the coordinator names.
//! The invariant has one conjunct per kind of item: the coordinator's versions, a sent packet, a
//! waiting transaction, a proxy's object. Every state of every behavior satisfies it.
#![allow(non_snake_case)]
use super::host::*;
use super::proof::*;
use super::spec::*;
use crate::framework::types::ObjId;
use verus_state_machines_macros::{case_on_init, case_on_next, state_machine};
use vstd::prelude::*;

state_machine! {
    #[verifier::reject_recursive_types(V)]
    Cluster<V, R> {
        fields {
            pub log: Log<V, R>,
            pub coordinator: Coordinator,
            pub proxies: Seq<Proxy<V, R>>,
            /// Every packet a host has sent. Receiving a packet leaves it here, so it can be
            /// received any number of times, in any order.
            pub sent: Set<Packet<V, R>>,
        }

        init! {
            initialize(log: Log<V, R>, proxy_count: nat) {
                require(log.wf());
                init log = log;
                init coordinator = Coordinator::init();
                init proxies = Seq::new(proxy_count, |p: int| Proxy::init(log));
                init sent = Set::empty();
            }
        }

        transition! {
            assign_versions() {
                require(pre.coordinator.can_assign_versions(pre.log));
                update coordinator = pre.coordinator.assign_versions(pre.log);
            }
        }

        transition! {
            forward_txn(index: nat, proxy: ProxyId) {
                require(pre.coordinator.can_forward_txn(pre.log, index));
                require(proxy < pre.proxies.len());
                let txn = pre.coordinator.forward_txn(pre.log, index, proxy);
                update coordinator = pre.coordinator.record_owner(pre.log, index, proxy);
                update sent = pre.sent.insert(Packet::Txn(txn));
            }
        }

        transition! {
            handle_txn(txn: DistributedTxn<V, R>) {
                require(pre.sent.contains(Packet::Txn(txn)));
                require(txn.proxy < pre.proxies.len());
                let received = pre.proxies[txn.proxy as int].handle_txn(txn);
                update proxies = pre.proxies.update(txn.proxy as int, received);
            }
        }

        transition! {
            send_request(txn: DistributedTxn<V, R>, object: ObjId) {
                require(txn.proxy < pre.proxies.len());
                require(pre.proxies[txn.proxy as int].can_send_request(txn, object));
                update sent = pre.sent.insert(Packet::Request(Proxy::request(txn, object)));
            }
        }

        transition! {
            handle_request(request: Request) {
                require(pre.sent.contains(Packet::Request(request)));
                require(request.to < pre.proxies.len());
                let received = pre.proxies[request.to as int].handle_request(request);
                update proxies = pre.proxies.update(request.to as int, received);
            }
        }

        transition! {
            send_reply(request: Request) {
                require(request.to < pre.proxies.len());
                let proxy = pre.proxies[request.to as int];
                require(proxy.can_reply(request));
                update proxies = pre.proxies.update(request.to as int, proxy.send_reply(request));
                update sent = pre.sent.insert(Packet::Reply(proxy.reply(request)));
            }
        }

        transition! {
            handle_reply(reply: Reply<V>) {
                require(pre.sent.contains(Packet::Reply(reply)));
                require(reply.to < pre.proxies.len());
                let updated = pre.proxies[reply.to as int].handle_reply(reply);
                update proxies = pre.proxies.update(reply.to as int, updated);
            }
        }

        transition! {
            execute(txn: DistributedTxn<V, R>, inputs: IMap<ObjId, V>) {
                require(txn.proxy < pre.proxies.len());
                let proxy = pre.proxies[txn.proxy as int];
                require(proxy.can_execute(txn, inputs));
                update proxies = pre.proxies.update(txn.proxy as int, proxy.execute(txn, inputs));
                update sent = pre.sent.insert(Packet::Result(Proxy::result(txn, inputs)));
            }
        }

        /// Each transaction has one task.
        #[invariant]
        pub fn log_wf(&self) -> bool {
            self.log.wf()
        }

        /// The coordinator's versions are the serial versions after the transactions it has
        /// assigned, and each assigned transaction has its serial input versions.
        #[invariant]
        pub fn coordinator_serial(&self) -> bool {
            let (log, coordinator) = (self.log, self.coordinator);
            &&& coordinator.next <= log.transactions.len()
            &&& coordinator.versions =~= versions_after(log, coordinator.next)
            &&& forall|i: nat| #[trigger] coordinator.input_versions.contains_key(i) ==> {
                &&& i < log.transactions.len()
                &&& coordinator.input_versions[i] == input_versions(log, i)
            }
        }

        /// Each forwarded transaction is a log entry with its task and serial input versions; each
        /// reply carries a serial copy. A result's index `i` is in the log; if the transactions
        /// before `i` respect their access sets, it shows that `i` does too, and is `i`'s serial
        /// result.
        #[invariant]
        pub fn packets_serial(&self) -> bool {
            let log = self.log;
            forall|packet: Packet<V, R>| #[trigger] self.sent.contains(packet) ==> match packet {
                Packet::Txn(txn) => txn.is_log_entry(log),
                Packet::Request(_) => true,
                Packet::Reply(reply) => is_serial_copy(log, reply.object, reply.copy),
                Packet::Result(execution) => {
                    &&& execution.index < log.transactions.len()
                    &&& prefix_respects_access(log, execution.index) ==> {
                        &&& prefix_respects_access(log, execution.index + 1)
                        &&& execution.result == serial_outputs(log)[execution.index as int].result
                    }
                },
            }
        }

        /// Each transaction a proxy waits on is a log entry.
        #[invariant]
        pub fn txns_serial(&self) -> bool {
            forall|p: int, txn: DistributedTxn<V, R>|
                0 <= p < self.proxies.len() && #[trigger] self.proxies[p].txns.contains(txn)
                    ==> txn.is_log_entry(self.log)
        }

        /// Each proxy's copy of each object is a serial copy.
        #[invariant]
        pub fn stores_serial(&self) -> bool {
            forall|p: int, o: ObjId|
                0 <= p < self.proxies.len() ==> is_serial_copy(
                    self.log,
                    o,
                    #[trigger] self.proxies[p].store[o],
                )
        }

        #[inductive(initialize)]
        pub fn initialize_inductive(post: Self, log: Log<V, R>, proxy_count: nat) {
            // Every copy is the initial copy: the serial copy before the first transaction.
            assert forall|p: int, o: ObjId| 0 <= p < post.proxies.len() implies
                #[trigger] post.proxies[p].store[o] == copy_after(log, 0, o) by {}
        }

        #[inductive(assign_versions)]
        pub fn assign_versions_inductive(pre: Self, post: Self) {
            lemma_version_step(pre.log, pre.coordinator.next);
        }

        /// The forwarded transaction is a log entry by `coordinator_serial`.
        #[inductive(forward_txn)]
        pub fn forward_txn_inductive(pre: Self, post: Self, index: nat, proxy: ProxyId) { }

        #[inductive(handle_txn)]
        pub fn handle_txn_inductive(pre: Self, post: Self, txn: DistributedTxn<V, R>) { }

        #[inductive(send_request)]
        pub fn send_request_inductive(
            pre: Self,
            post: Self,
            txn: DistributedTxn<V, R>,
            object: ObjId,
        ) {
        }

        #[inductive(handle_request)]
        pub fn handle_request_inductive(pre: Self, post: Self, request: Request) { }

        /// The reply's version is serial by `stores_serial`.
        #[inductive(send_reply)]
        pub fn send_reply_inductive(pre: Self, post: Self, request: Request) { }

        /// The updated version is serial by `packets_serial`.
        #[inductive(handle_reply)]
        pub fn handle_reply_inductive(pre: Self, post: Self, reply: Reply<V>) { }

        /// `txn` is log entry `i` by `packets_serial`, and its inputs are serial by `stores_serial`.
        #[inductive(execute)]
        pub fn execute_inductive(pre: Self, post: Self, txn: DistributedTxn<V, R>, inputs: IMap<ObjId, V>) {
            let (log, i) = (pre.log, txn.index);
            let (access_set, proxy) = (txn.transaction.access_set, pre.proxies[txn.proxy as int]);
            if prefix_respects_access(log, i) {
                assert forall|o: ObjId| #[trigger] access_set.contains(o) implies state_after(log, i).get(o)
                    == inputs.get(o) by {
                    lemma_serial_copy_value(log, o, proxy.store[o], i);
                }
                lemma_output_is_serial(log, i, inputs);
            }
            lemma_version_step(log, i);
            assert forall|o: ObjId| #[trigger] access_set.contains(o) implies version_after(log, i + 1, o)
                == copy_after(log, i + 1, o).version by {}
        }
    }
}

verus! {

/// A behavior: an initial state followed by protocol steps.
pub open spec fn is_behavior<V, R>(b: Seq<Cluster::State<V, R>>) -> bool {
    &&& b.len() > 0
    &&& Cluster::State::init(b[0])
    &&& forall|k: int| 0 <= k < b.len() - 1 ==> Cluster::State::next(#[trigger] b[k], b[k + 1])
}

/// Some behavior ends in `s`.
pub open spec fn reachable<V, R>(s: Cluster::State<V, R>) -> bool {
    exists|b: Seq<Cluster::State<V, R>>| #[trigger] is_behavior(b) && b.last() == s
}

/// Every state of every behavior satisfies the invariant.
pub proof fn lemma_invariant_always<V, R>(b: Seq<Cluster::State<V, R>>, k: int)
    requires
        is_behavior(b),
        0 <= k < b.len(),
    ensures
        b[k].invariant(),
    decreases k,
{
    if k == 0 {
        case_on_init!{b[0], Cluster::<V, R> => {
            initialize(log, proxy_count) => {
                Cluster::State::initialize_inductive(b[0], log, proxy_count);
            }
        }}
    } else {
        lemma_invariant_always(b, k - 1);
        let (pre, post) = (b[k - 1], b[k]);
        case_on_next!{pre, post, Cluster::<V, R> => {
            assign_versions() => {
                Cluster::State::assign_versions_inductive(pre, post);
            }
            forward_txn(index, proxy) => {
                Cluster::State::forward_txn_inductive(pre, post, index, proxy);
            }
            handle_txn(txn) => {
                Cluster::State::handle_txn_inductive(pre, post, txn);
            }
            send_request(txn, object) => {
                Cluster::State::send_request_inductive(pre, post, txn, object);
            }
            handle_request(request) => {
                Cluster::State::handle_request_inductive(pre, post, request);
            }
            send_reply(request) => {
                Cluster::State::send_reply_inductive(pre, post, request);
            }
            handle_reply(reply) => {
                Cluster::State::handle_reply_inductive(pre, post, reply);
            }
            execute(txn, inputs) => {
                Cluster::State::execute_inductive(pre, post, txn, inputs);
            }
        }}
    }
}

} // verus!
