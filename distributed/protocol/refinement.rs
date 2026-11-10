//! The results of a log prefix whose transactions all have results are serial, and so is every
//! copy at an object's final version once the whole log has results.
use super::host::*;
use super::machine::*;
use super::proof::*;
use super::spec::*;
use crate::framework::proof::task::lemma_sequential_output_at;
use crate::framework::spec::sequential::Transaction;
use crate::framework::spec::task::*;
use crate::framework::types::ObjId;
use vstd::prelude::*;

verus! {

/// Some proxy has sent a result of transaction `i`.
pub open spec fn has_result<V, R>(s: Cluster::State<V, R>, i: nat) -> bool {
    exists|result: R| #[trigger]
        s.sent.contains(Packet::Result(ExecutionResult { index: i, result }))
}

/// Each of the first `n` transactions has a result.
pub open spec fn prefix_has_results<V, R>(s: Cluster::State<V, R>, n: nat) -> bool {
    forall|i: nat| i < n ==> #[trigger] has_result(s, i)
}

/// `copy` is some proxy's copy of `o`, or a sent reply carries it.
pub open spec fn has_copy<V, R>(s: Cluster::State<V, R>, o: ObjId, copy: ObjectCopy<V>) -> bool {
    ||| exists|p: int| 0 <= p < s.proxies.len() && #[trigger] s.proxies[p].store[o] == copy
    ||| exists|to: ProxyId| #[trigger] s.sent.contains(Packet::Reply(Reply { to, object: o, copy }))
}

/// A reachable state satisfies the invariant, and the transactions of a prefix that has results
/// respect their access sets: each result shows that its own transaction does.
proof fn lemma_prefix_respects_access<V, R>(s: Cluster::State<V, R>, n: nat)
    requires
        reachable(s),
        prefix_has_results(s, n),
    ensures
        s.invariant(),
        prefix_respects_access(s.log, n),
    decreases n,
{
    let b = choose|b: Seq<Cluster::State<V, R>>| is_behavior(b) && b.last() == s;
    lemma_invariant_always(b, b.len() - 1);
    if n > 0 {
        lemma_prefix_respects_access(s, (n - 1) as nat);
        assert(has_result(s, (n - 1) as nat));
    }
}

/// Once every transaction before `i` has a result, every result of `i` is log entry `i`'s result
/// in the serial run of the log.
pub proof fn theorem_results_serial<V, R>(s: Cluster::State<V, R>, i: nat, result: R)
    requires
        reachable(s),
        prefix_has_results(s, i),
        s.sent.contains(Packet::Result(ExecutionResult { index: i, result })),
    ensures
        i < s.log.transactions.len(),
        result == serial_outputs(s.log)[i as int].result,
{
    lemma_prefix_respects_access(s, i);
}

/// Once every transaction has a result, every copy that is at an object's final version holds
/// the object's value after the serial run of the log. This does not say that such a copy exists.
pub proof fn theorem_final_values_serial<V, R>(
    s: Cluster::State<V, R>,
    o: ObjId,
    copy: ObjectCopy<V>,
)
    requires
        reachable(s),
        prefix_has_results(s, s.log.transactions.len()),
        has_copy(s, o, copy),
        copy.version == version_after(s.log, s.log.transactions.len(), o),
    ensures
        copy.value == values_after(s.log.initial, serial_outputs(s.log)).get(o),
{
    let (log, len) = (s.log, s.log.transactions.len());
    lemma_prefix_respects_access(s, len);
    lemma_serial_copy_value(log, o, copy, len);
    lemma_sequential_output_at(log.initial, log.tasks, 0);
    assert(serial_outputs(log).take(len as int) =~= serial_outputs(log));
}

/// Two clusters with the same log send the same result of transaction `i` once every
/// transaction before `i` has a result in both, whatever their proxy counts, placements, and
/// schedules.
pub proof fn theorem_deployment_independent<V, R>(
    s1: Cluster::State<V, R>,
    s2: Cluster::State<V, R>,
    i: nat,
    result1: R,
    result2: R,
)
    requires
        reachable(s1),
        reachable(s2),
        s1.log == s2.log,
        prefix_has_results(s1, i),
        prefix_has_results(s2, i),
        s1.sent.contains(Packet::Result(ExecutionResult { index: i, result: result1 })),
        s2.sent.contains(Packet::Result(ExecutionResult { index: i, result: result2 })),
    ensures
        result1 == result2,
{
    theorem_results_serial(s1, i, result1);
    theorem_results_serial(s2, i, result2);
}

/// The theorems' hypotheses are satisfiable. Two transactions on one object run on two proxies;
/// the second proxy pulls the first one's output, and writes the copy at the final version.
pub proof fn lemma_complete_run_exists() -> (s: Cluster::State<int, Option<int>>)
    ensures
        reachable(s),
        prefix_has_results(s, 2),
        s.log.transactions.len() == 2,
        s.sent.contains(Packet::Result(ExecutionResult { index: 1, result: Some(1int) })),
        has_copy(
            s,
            ObjId { id: 0 },
            ObjectCopy { version: version_after(s.log, 2, ObjId { id: 0 }), value: Some(1int) },
        ),
{
    let a = ObjId { id: 0 };
    let access_set = ISet::empty().insert(a);
    let task = |state: IMap<ObjId, int>|
        TaskOutput { result: state.get(a), writes: seq![(a, 1int)] };
    let log = Log {
        initial: IMap::empty(),
        transactions: seq![
            Transaction { task_id: 0, access_set },
            Transaction { task_id: 1, access_set },
        ],
        tasks: seq![task, task],
    };
    let s0 = Cluster::State {
        log,
        coordinator: Coordinator::init(),
        proxies: Seq::new(2, |p: int| Proxy::init(log)),
        sent: ISet::empty(),
    };
    Cluster::show::initialize(s0, log, 2);

    // The coordinator forwards transaction 0 to proxy 0, and transaction 1 to proxy 1, naming
    // proxy 0 as the source of `a`.
    let txn0 = s0.coordinator.forward_txn(log, 0);
    let s1 = Cluster::State {
        coordinator: s0.coordinator.assign_versions(log, 0),
        sent: s0.sent.insert(Packet::DistributedTxn(txn0)),
        ..s0
    };
    Cluster::show::forward_txn(s0, s1, 0);
    let txn1 = s1.coordinator.forward_txn(log, 1);
    let s2 = Cluster::State {
        coordinator: s1.coordinator.assign_versions(log, 1),
        sent: s1.sent.insert(Packet::DistributedTxn(txn1)),
        ..s1
    };
    Cluster::show::forward_txn(s1, s2, 1);

    // Proxy 0 waits on its own `a`; proxy 1 asks proxy 0 for it.
    let s3 = Cluster::State {
        proxies: s2.proxies.update(0, s2.proxies[0].handle_txn(txn0)),
        sent: s2.sent + Proxy::fetches(txn0),
        ..s2
    };
    Cluster::show::handle_txn(s2, s3, txn0);
    let s4 = Cluster::State {
        proxies: s3.proxies.update(1, s3.proxies[1].handle_txn(txn1)),
        sent: s3.sent + Proxy::fetches(txn1),
        ..s3
    };
    Cluster::show::handle_txn(s3, s4, txn1);
    let request = Proxy::<int, Option<int>>::request(txn1, a);
    assert(txn1.transaction.access_set.contains(a));
    assert(Proxy::fetches(txn1).contains(Packet::Request(request)));

    // Proxy 0 runs transaction 0; then it receives the request and replies.
    let inputs0 = IMap::empty();
    let result0 = Packet::Result(Proxy::result(txn0, inputs0));
    let s5 = Cluster::State {
        proxies: s4.proxies.update(0, s4.proxies[0].execute(txn0, inputs0)),
        sent: s4.sent.insert(result0),
        ..s4
    };
    Cluster::show::execute(s4, s5, txn0, inputs0);
    let s6 = Cluster::State {
        proxies: s5.proxies.update(0, s5.proxies[0].handle_request(request)),
        ..s5
    };
    Cluster::show::handle_request(s5, s6, request);
    let reply = s6.proxies[0].reply(request);
    let s7 = Cluster::State {
        proxies: s6.proxies.update(0, s6.proxies[0].send_reply(request)),
        sent: s6.sent.insert(Packet::Reply(reply)),
        ..s6
    };
    Cluster::show::send_reply(s6, s7, request);

    // Proxy 1 updates `a` and signals it, then runs transaction 1.
    let s8 = Cluster::State {
        proxies: s7.proxies.update(1, s7.proxies[1].handle_reply(reply)),
        ..s7
    };
    Cluster::show::handle_reply(s7, s8, reply);
    let inputs1 = IMap::empty().insert(a, 1int);
    let result1 = Packet::Result(Proxy::result(txn1, inputs1));
    let s9 = Cluster::State {
        proxies: s8.proxies.update(1, s8.proxies[1].execute(txn1, inputs1)),
        sent: s8.sent.insert(result1),
        ..s8
    };
    Cluster::show::execute(s8, s9, txn1, inputs1);

    let b = seq![s0, s1, s2, s3, s4, s5, s6, s7, s8, s9];
    assert(is_behavior(b) && b.last() == s9);
    assert(s9.sent.contains(result0) && s9.sent.contains(result1));
    lemma_version_step(log, 0);
    lemma_version_step(log, 1);
    assert(s9.proxies[1].store[a].version == version_after(log, 2, a));
    s9
}

} // verus!
