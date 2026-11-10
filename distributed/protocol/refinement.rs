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
        sent: Set::empty(),
    };
    Cluster::show::initialize(s0, log, 2);

    // The coordinator assigns both transactions and forwards them to proxies 0 and 1.
    let s1 = Cluster::State { coordinator: s0.coordinator.assign_versions(log), ..s0 };
    Cluster::show::assign_versions(s0, s1);
    let s2 = Cluster::State { coordinator: s1.coordinator.assign_versions(log), ..s1 };
    Cluster::show::assign_versions(s1, s2);
    let txn0 = s2.coordinator.forward_txn(log, 0, 0);
    let s3 = Cluster::State { sent: s2.sent.insert(Packet::DistributedTxn(txn0)), ..s2 };
    Cluster::show::forward_txn(s2, s3, 0, 0);
    let txn1 = s3.coordinator.forward_txn(log, 1, 1);
    let s4 = Cluster::State { sent: s3.sent.insert(Packet::DistributedTxn(txn1)), ..s3 };
    Cluster::show::forward_txn(s3, s4, 1, 1);

    // Proxy 0 runs transaction 0 on the initial copy.
    let inputs0 = IMap::empty();
    let proxy = s4.proxies[0].read_input(txn0, a);
    let s5 = Cluster::State { proxies: s4.proxies.update(0, proxy), ..s4 };
    Cluster::show::read_input(s4, s5, txn0, a);
    let proxy = s5.proxies[0].write_output(txn0, inputs0, a);
    let s6 = Cluster::State { proxies: s5.proxies.update(0, proxy), ..s5 };
    Cluster::show::write_output(s5, s6, txn0, inputs0, a);
    let result0 = Packet::Result(Proxy::send_result(txn0, inputs0));
    let s7 = Cluster::State { sent: s6.sent.insert(result0), ..s6 };
    Cluster::show::send_result(s6, s7, txn0, inputs0);

    // Proxy 1 pulls the output from proxy 0, then runs transaction 1 on it.
    let request = Request { from: 1, to: 0, object: a, version: txn1.input_versions[a] };
    let s8 = Cluster::State { sent: s7.sent.insert(Packet::Request(request)), ..s7 };
    Cluster::show::send_request(s7, s8, request);
    let reply = s8.proxies[0].handle_request(request);
    let s9 = Cluster::State { sent: s8.sent.insert(Packet::Reply(reply)), ..s8 };
    Cluster::show::handle_request(s8, s9, request);
    let proxy = s9.proxies[1].handle_reply(reply);
    let s10 = Cluster::State { proxies: s9.proxies.update(1, proxy), ..s9 };
    Cluster::show::handle_reply(s9, s10, reply);
    let inputs1 = IMap::empty().insert(a, 1int);
    let proxy = s10.proxies[1].read_input(txn1, a);
    let s11 = Cluster::State { proxies: s10.proxies.update(1, proxy), ..s10 };
    Cluster::show::read_input(s10, s11, txn1, a);
    let proxy = s11.proxies[1].write_output(txn1, inputs1, a);
    let s12 = Cluster::State { proxies: s11.proxies.update(1, proxy), ..s11 };
    Cluster::show::write_output(s11, s12, txn1, inputs1, a);
    let result1 = Packet::Result(Proxy::send_result(txn1, inputs1));
    let s13 = Cluster::State { sent: s12.sent.insert(result1), ..s12 };
    Cluster::show::send_result(s12, s13, txn1, inputs1);

    let b = seq![s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13];
    assert(is_behavior(b) && b.last() == s13);
    assert(s13.sent.contains(result0) && s13.sent.contains(result1));
    lemma_version_step(log, 0);
    lemma_version_step(log, 1);
    assert(s13.proxies[1].store[a].version == version_after(log, 2, a));
    s13
}

} // verus!
