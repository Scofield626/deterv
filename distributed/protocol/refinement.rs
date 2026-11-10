//! Once the first `n` transactions have results, the cluster's execution records are valid
//! executions of them. So, by the framework's value refinement, their results and the copies at
//! the versions after them are those of running the `n` transactions one at a time.
use super::host::*;
use super::machine::*;
use super::proof::*;
use super::spec::*;
use crate::framework::proof::task::lemma_task_value_refinement;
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

/// The outputs of running the first `n` transactions one at a time.
pub open spec fn serial_outputs<V, R>(log: Log<V, R>, n: nat) -> Seq<TaskOutput<V, R>> {
    sequential_outputs(log.initial, log.tasks.take(n as int))
}

/// A reachable state satisfies the invariant. Once the first `n` transactions have results, they
/// are recorded, and their records' outputs are the serial outputs.
proof fn lemma_records_serial<V, R>(s: Cluster::State<V, R>, n: nat)
    requires
        reachable(s),
        n <= s.log.transactions.len(),
        prefix_has_results(s, n),
    ensures
        s.invariant(),
        forall|i: nat| i < n ==> s.executed.contains_key(i),
        execution_outputs(executions(s.log, s.executed, n)) == serial_outputs(s.log, n),
{
    let b = choose|b: Seq<Cluster::State<V, R>>| is_behavior(b) && b.last() == s;
    lemma_invariant_always(b, b.len() - 1);
    assert forall|i: nat| i < n implies s.executed.contains_key(i) by {
        assert(has_result(s, i));
    }
    lemma_valid_executions(s.log, s.executed, n);
    lemma_task_value_refinement(
        s.log.initial,
        s.log.tasks.take(n as int),
        executions(s.log, s.executed, n),
    );
}

/// Once the first `n` transactions have results, every result of each of them is its result when
/// the `n` run one at a time.
pub proof fn theorem_results_serial<V, R>(s: Cluster::State<V, R>, n: nat, i: nat, result: R)
    requires
        reachable(s),
        i < n <= s.log.transactions.len(),
        prefix_has_results(s, n),
        s.sent.contains(Packet::Result(ExecutionResult { index: i, result })),
    ensures
        result == serial_outputs(s.log, n)[i as int].result,
{
    lemma_records_serial(s, n);
}

/// Once the first `n` transactions have results, every copy at an object's version after them
/// holds the object's value after the `n` run one at a time. This does not say that such a copy
/// exists.
pub proof fn theorem_values_serial<V, R>(
    s: Cluster::State<V, R>,
    n: nat,
    o: ObjId,
    copy: ObjectCopy<V>,
)
    requires
        reachable(s),
        n <= s.log.transactions.len(),
        prefix_has_results(s, n),
        has_copy(s, o, copy),
        copy.version == version_after(s.log, n, o),
    ensures
        copy.value == values_after(s.log.initial, serial_outputs(s.log, n)).get(o),
{
    lemma_records_serial(s, n);
    lemma_written_copy_value(s.log, s.executed, n, n, o, copy);
    assert(executions(s.log, s.executed, n).take(n as int) =~= executions(s.log, s.executed, n));
}

/// Two clusters with the same log send the same result of transaction `i` once the first `n`
/// transactions have results in both, whatever their proxy counts, placements, and schedules.
pub proof fn theorem_deployment_independent<V, R>(
    s1: Cluster::State<V, R>,
    s2: Cluster::State<V, R>,
    n: nat,
    i: nat,
    result1: R,
    result2: R,
)
    requires
        reachable(s1),
        reachable(s2),
        s1.log == s2.log,
        i < n <= s1.log.transactions.len(),
        prefix_has_results(s1, n),
        prefix_has_results(s2, n),
        s1.sent.contains(Packet::Result(ExecutionResult { index: i, result: result1 })),
        s2.sent.contains(Packet::Result(ExecutionResult { index: i, result: result2 })),
    ensures
        result1 == result2,
{
    theorem_results_serial(s1, n, i, result1);
    theorem_results_serial(s2, n, i, result2);
}

} // verus!
