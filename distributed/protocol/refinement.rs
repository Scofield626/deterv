//! The cluster refines `Serial`, the specification: `execute` sends a serial result, and every
//! other step sends none. So the results of a log prefix whose transactions all have results
//! are serial, and so is every copy at an object's final version once the whole log has results.
#![allow(non_snake_case)]
use super::host::*;
use super::machine::*;
use super::proof::*;
use super::spec::*;
use crate::framework::proof::task::lemma_sequential_output_at;
use crate::framework::spec::sequential::Transaction;
use crate::framework::spec::task::*;
use crate::framework::types::ObjId;
use verus_state_machines_macros::{case_on_init, case_on_next, state_machine};
use vstd::prelude::*;

// The specification: the serial results of a log, sent in any order.
state_machine! {
    #[verifier::reject_recursive_types(V)]
    #[verifier::reject_recursive_types(R)]
    Serial<V, R> {
        fields {
            pub log: Log<V, R>,
            pub results: ISet<ExecutionResult<R>>,
        }

        init! {
            initialize(log: Log<V, R>) {
                require(log.wf());
                init log = log;
                init results = ISet::empty();
            }
        }

        transition! {
            send_result(execution: ExecutionResult<R>) {
                require(execution.is_serial(pre.log));
                update results = pre.results.insert(execution);
            }
        }
    }
}

verus! {

/// The cluster's log, and the results its proxies have sent.
pub open spec fn interp<V, R>(s: Cluster::State<V, R>) -> Serial::State<V, R> {
    Serial::State {
        log: s.log,
        results: ISet::new(
            |execution: ExecutionResult<R>| s.sent.contains(Packet::Result(execution)),
        ),
    }
}

/// An initial cluster is an initial state of the specification.
pub proof fn theorem_init_refines<V, R>(s: Cluster::State<V, R>)
    requires
        Cluster::State::init(s),
    ensures
        Serial::State::init(interp(s)),
{
    case_on_init!{s, Cluster::<V, R> => {
        initialize(log, proxy_count) => {
            assert(interp(s).results =~= ISet::empty());
            Serial::show::initialize(interp(s), log);
        }
    }}
}

/// `execute` is a step of the specification; no other step changes the specification's state.
pub proof fn theorem_next_refines<V, R>(pre: Cluster::State<V, R>, post: Cluster::State<V, R>)
    requires
        pre.invariant(),
        Cluster::State::next(pre, post),
    ensures
        Serial::State::next(interp(pre), interp(post)) || interp(pre) == interp(post),
{
    case_on_next!{pre, post, Cluster::<V, R> => {
        assign_versions() => {}
        forward_txn(index, proxy) => {
            assert(interp(pre).results =~= interp(post).results);
        }
        handle_txn(txn) => {}
        send_request(txn, object) => {
            assert(interp(pre).results =~= interp(post).results);
        }
        handle_request(request) => {}
        send_reply(request) => {
            assert(interp(pre).results =~= interp(post).results);
        }
        handle_reply(reply) => {}
        execute(txn, inputs) => {
            Cluster::State::execute_inductive(pre, post, txn, inputs);
            let execution = Proxy::result(txn, inputs);
            assert(post.sent.contains(Packet::Result(execution)));
            assert(interp(post).results =~= interp(pre).results.insert(execution));
            Serial::show::send_result(interp(pre), interp(post), execution);
        }
    }}
}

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

    // The coordinator assigns both transactions their versions, then forwards transaction 0 to
    // proxy 0, and transaction 1 to proxy 1, naming proxy 0 as the source of `a`.
    let a1 = Cluster::State { coordinator: s0.coordinator.assign_versions(log), ..s0 };
    Cluster::show::assign_versions(s0, a1);
    let a2 = Cluster::State { coordinator: a1.coordinator.assign_versions(log), ..a1 };
    Cluster::show::assign_versions(a1, a2);
    let txn0 = a2.coordinator.forward_txn(log, 0, 0);
    let s1 = Cluster::State {
        coordinator: a2.coordinator.record_owner(log, 0, 0),
        sent: a2.sent.insert(Packet::Txn(txn0)),
        ..a2
    };
    Cluster::show::forward_txn(a2, s1, 0, 0);
    let txn1 = s1.coordinator.forward_txn(log, 1, 1);
    let s2 = Cluster::State {
        coordinator: s1.coordinator.record_owner(log, 1, 1),
        sent: s1.sent.insert(Packet::Txn(txn1)),
        ..s1
    };
    Cluster::show::forward_txn(s1, s2, 1, 1);

    // Proxy 0 waits on its own `a`; proxy 1 asks proxy 0 for it.
    let s3 = Cluster::State { proxies: s2.proxies.update(0, s2.proxies[0].handle_txn(txn0)), ..s2 };
    Cluster::show::handle_txn(s2, s3, txn0);
    let s3b = Cluster::State {
        proxies: s3.proxies.update(1, s3.proxies[1].handle_txn(txn1)),
        ..s3
    };
    Cluster::show::handle_txn(s3, s3b, txn1);
    let request = Proxy::<int, Option<int>>::request(txn1, a);
    let s4 = Cluster::State { sent: s3b.sent.insert(Packet::Request(request)), ..s3b };
    Cluster::show::send_request(s3b, s4, txn1, a);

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

    let b = seq![s0, a1, a2, s1, s2, s3, s3b, s4, s5, s6, s7, s8, s9];
    assert(is_behavior(b) && b.last() == s9);
    assert(s9.sent.contains(result0) && s9.sent.contains(result1));
    lemma_version_step(log, 0);
    lemma_version_step(log, 1);
    assert(s9.proxies[1].store[a].version == version_after(log, 2, a));
    s9
}

} // verus!
