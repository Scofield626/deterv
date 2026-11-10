//! The results of a log prefix whose transactions all have results are serial, and so is every
//! copy at an object's final version once the whole log has results.
use super::host::*;
use super::machine::*;
use super::proof::*;
use super::spec::*;
use crate::framework::proof::task::lemma_sequential_output_at;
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

} // verus!
