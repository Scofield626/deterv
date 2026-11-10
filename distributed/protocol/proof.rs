//! A version names one written copy, so the execution records are valid executions of the log;
//! none of these lemmas mentions protocol state.
use super::spec::*;
use crate::framework::proof::sequential::lemma_access_count_take;
use crate::framework::proof::task::lemma_apply_writes_get;
use crate::framework::spec::task::*;
use crate::framework::types::ObjId;
use vstd::prelude::*;

verus! {

/// Transaction `n` advances the version of each object it declares, and of no other.
pub proof fn lemma_version_step<V, R>(log: Log<V, R>, n: nat)
    requires
        n < log.transactions.len(),
    ensures
        forall|o: ObjId| #[trigger]
            version_after(log, n + 1, o) == if log.transactions[n as int].access_set.contains(o) {
                version_after(log, n, o) + 1
            } else {
                version_after(log, n, o)
            },
{
    assert(log.transactions.take(n as int + 1).drop_last() =~= log.transactions.take(n as int));
}

/// Two transactions that declare `o` read it at different versions.
proof fn lemma_one_reader_per_version<V, R>(log: Log<V, R>, i: nat, j: nat, o: ObjId)
    requires
        i < j < log.transactions.len(),
        log.transactions[i as int].access_set.contains(o),
    ensures
        version_after(log, i, o) < version_after(log, j, o),
{
    lemma_version_step(log, i);
    assert(version_after(log, i + 1, o) == version_after(log, i, o) + 1);
    let prefix = log.transactions.take(j as int);
    lemma_access_count_take(prefix, i as int + 1, o);
    assert(prefix.take(i as int + 1) =~= log.transactions.take(i as int + 1));
}

/// Written copies of `o` at one version are equal.
pub proof fn lemma_one_copy_per_version<V, R>(
    log: Log<V, R>,
    executed: Map<nat, IMap<ObjId, V>>,
    o: ObjId,
    copy1: ObjectCopy<V>,
    copy2: ObjectCopy<V>,
)
    requires
        executed_ok(log, executed),
        is_written_copy(log, executed, o, copy1),
        is_written_copy(log, executed, o, copy2),
        copy1.version == copy2.version,
    ensures
        copy1 == copy2,
{
    if copy1 != copy2 {
        // Neither is the initial copy, so two transactions wrote them after reading one version.
        let i = choose|i: nat| wrote_copy(log, executed, i, o, copy1);
        let j = choose|j: nat| wrote_copy(log, executed, j, o, copy2);
        if i < j {
            lemma_one_reader_per_version(log, i, j, o);
        } else if j < i {
            lemma_one_reader_per_version(log, j, i, o);
        }
    }
}

/// Transaction `i` has one output on inputs that agree on its access set, and writes the same
/// copies.
pub proof fn lemma_agreeing_inputs<V, R>(
    log: Log<V, R>,
    i: nat,
    inputs1: IMap<ObjId, V>,
    inputs2: IMap<ObjId, V>,
)
    requires
        respects_access(log.tasks[i as int], log.transactions[i as int].access_set, inputs1),
        values_agree_on(inputs1, inputs2, log.transactions[i as int].access_set),
    ensures
        (log.tasks[i as int])(inputs1) == (log.tasks[i as int])(inputs2),
        forall|o: ObjId| #[trigger]
            log.transactions[i as int].access_set.contains(o) ==> output_copy(log, i, inputs1, o)
                == output_copy(log, i, inputs2, o),
{
    let writes = (log.tasks[i as int])(inputs1).writes;
    assert forall|o: ObjId| #[trigger]
        log.transactions[i as int].access_set.contains(o) implies output_copy(log, i, inputs1, o)
        == output_copy(log, i, inputs2, o) by {
        lemma_apply_writes_get(inputs1, writes, o);
        lemma_apply_writes_get(inputs2, writes, o);
    }
}

/// Once the first `n` transactions are recorded, a written copy at `o`'s version after the first
/// `p` of them holds the value their records leave.
pub proof fn lemma_written_copy_value<V, R>(
    log: Log<V, R>,
    executed: Map<nat, IMap<ObjId, V>>,
    n: nat,
    p: nat,
    o: ObjId,
    copy: ObjectCopy<V>,
)
    requires
        p <= n <= log.transactions.len(),
        forall|i: nat| i < n ==> executed.contains_key(i),
        executed_ok(log, executed),
        is_written_copy(log, executed, o, copy),
        copy.version == version_after(log, p, o),
    ensures
        copy.value == values_after(
            log.initial,
            execution_outputs(executions(log, executed, n).take(p as int)),
        ).get(o),
    decreases p,
{
    let records = executions(log, executed, n);
    if p == 0 {
        assert(log.transactions.take(0) =~= Seq::empty());
        assert(execution_outputs(records.take(0)) =~= Seq::empty());
    } else {
        let q = (p - 1) as nat;
        let (access_set, writes) = (
            log.transactions[q as int].access_set,
            records[q as int].output.writes,
        );
        let before = values_after(log.initial, execution_outputs(records.take(q as int)));
        assert(execution_outputs(records.take(p as int)).drop_last() =~= execution_outputs(
            records.take(q as int),
        ));
        assert(executed.contains_key(q));
        lemma_version_step(log, q);
        assert(version_after(log, q + 1, o) == version_after(log, p, o));
        lemma_apply_writes_get(before, writes, o);
        lemma_apply_writes_get(executed[q], writes, o);
        if access_set.contains(o) {
            // Transaction `q` wrote the copy, on an input that the records before it leave.
            let output = output_copy(log, q, executed[q], o);
            assert(wrote_copy(log, executed, q, o, output));
            lemma_one_copy_per_version(log, executed, o, copy, output);
            let input = ObjectCopy { version: version_after(log, q, o), value: executed[q].get(o) };
            lemma_written_copy_value(log, executed, n, q, o, input);
        } else {
            lemma_written_copy_value(log, executed, n, q, o, copy);
        }
    }
}

/// Once the first `n` transactions are recorded, their records are valid executions of them:
/// each ran on the values that the records before it leave.
pub proof fn lemma_valid_executions<V, R>(
    log: Log<V, R>,
    executed: Map<nat, IMap<ObjId, V>>,
    n: nat,
)
    requires
        log.wf(),
        n <= log.transactions.len(),
        forall|i: nat| i < n ==> executed.contains_key(i),
        executed_ok(log, executed),
    ensures
        valid_executions(log.initial, log.tasks.take(n as int), executions(log, executed, n)),
{
    let records = executions(log, executed, n);
    assert forall|i: int| 0 <= i < n implies {
        let record = #[trigger] records[i];
        &&& record.output == log.tasks.take(n as int)[i](record.inputs)
        &&& reads_determine_output(log.tasks.take(n as int)[i], record.inputs, record.reads)
        &&& values_agree_on(
            record.inputs,
            values_after(log.initial, execution_outputs(records.take(i))),
            record.reads,
        )
    } by {
        assert(executed.contains_key(i as nat));
        assert forall|o: ObjId| #[trigger]
            records[i].reads.contains(o) implies records[i].inputs.get(o) == values_after(
            log.initial,
            execution_outputs(records.take(i)),
        ).get(o) by {
            let input = ObjectCopy {
                version: version_after(log, i as nat, o),
                value: executed[i as nat].get(o),
            };
            lemma_written_copy_value(log, executed, n, i as nat, o, input);
        }
    }
}

} // verus!
