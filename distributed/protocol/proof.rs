//! Lemmas about the serial reference functions; none mentions protocol state.
use super::spec::*;
use crate::framework::proof::sequential::lemma_access_count_take;
use crate::framework::proof::task::{lemma_apply_writes_get, lemma_sequential_output_at};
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

/// An object's version never decreases along the log.
proof fn lemma_version_monotone<V, R>(log: Log<V, R>, n1: nat, n2: nat, o: ObjId)
    requires
        n1 <= n2 <= log.transactions.len(),
    ensures
        version_after(log, n1, o) <= version_after(log, n2, o),
{
    let prefix = log.transactions.take(n2 as int);
    lemma_access_count_take(prefix, n1 as int, o);
    assert(prefix.take(n1 as int) =~= log.transactions.take(n1 as int));
}

/// An object's copies after two log prefixes are equal if their versions are, and the longer
/// prefix respects its access sets.
proof fn lemma_same_version_same_value<V, R>(log: Log<V, R>, n1: nat, n2: nat, o: ObjId)
    requires
        log.wf(),
        n1 <= n2 <= log.transactions.len(),
        prefix_respects_access(log, n2),
        copy_after(log, n1, o).version == copy_after(log, n2, o).version,
    ensures
        copy_after(log, n1, o) == copy_after(log, n2, o),
    decreases n2,
{
    if n1 < n2 {
        let n = (n2 - 1) as nat;
        lemma_version_monotone(log, n1, n, o);
        lemma_version_step(log, n);
        assert(version_after(log, n + 1, o) == version_after(log, n2, o));
        lemma_same_version_same_value(log, n1, n, o);
        lemma_sequential_output_at(log.initial, log.tasks, n as int);
        lemma_apply_writes_get(state_after(log, n), serial_outputs(log)[n as int].writes, o);
    }
}

/// A serial copy of `o` at `o`'s version after the first `m` transactions holds `o`'s value
/// after them, if they respect their access sets and `m` is the whole log or transaction `m`
/// declares `o`.
pub proof fn lemma_serial_copy_value<V, R>(log: Log<V, R>, o: ObjId, copy: ObjectCopy<V>, m: nat)
    requires
        log.wf(),
        m == log.transactions.len() || (m < log.transactions.len()
            && log.transactions[m as int].access_set.contains(o)),
        prefix_respects_access(log, m),
        is_serial_copy(log, o, copy),
        copy.version == version_after(log, m, o),
    ensures
        copy.value == state_after(log, m).get(o),
{
    // A prefix that leaves `o` at the copy's version has at most `m` transactions, because an
    // access by transaction `m` advances the version; it leaves `o` as the first `m` do.
    assert forall|n: nat|
        n <= log.transactions.len() && copy.version == #[trigger] copy_after(
            log,
            n,
            o,
        ).version implies n <= m && copy_after(log, n, o) == copy_after(log, m, o) by {
        if n > m {
            lemma_version_step(log, m);
            lemma_version_monotone(log, m + 1, n, o);
        }
        lemma_same_version_same_value(log, n, m, o);
    }
}

/// Let `inputs` agree with the state before transaction `i` on `i`'s access set. If `i`
/// respects its access set on `inputs`, it does on that state. If it does on that state, it
/// produces its serial output on `inputs`, and its writes leave its declared objects at their
/// values after `i`.
pub proof fn lemma_output_is_serial<V, R>(log: Log<V, R>, i: nat, inputs: IMap<ObjId, V>)
    requires
        log.wf(),
        i < log.transactions.len(),
        values_agree_on(state_after(log, i), inputs, log.transactions[i as int].access_set),
    ensures
        respects_access(log.tasks[i as int], log.transactions[i as int].access_set, inputs)
            ==> respects_access(
            log.tasks[i as int],
            log.transactions[i as int].access_set,
            state_after(log, i),
        ),
        respects_access(
            log.tasks[i as int],
            log.transactions[i as int].access_set,
            state_after(log, i),
        ) ==> {
            &&& (log.tasks[i as int])(inputs) == serial_outputs(log)[i as int]
            &&& values_agree_on(
                state_after(log, i + 1),
                apply_writes(inputs, serial_outputs(log)[i as int].writes),
                log.transactions[i as int].access_set,
            )
        },
{
    let (task, access_set, state) = (
        log.tasks[i as int],
        log.transactions[i as int].access_set,
        state_after(log, i),
    );
    if respects_access(task, access_set, inputs) {
        assert(values_agree_on(inputs, state, access_set));
        assert forall|other: IMap<ObjId, V>| values_agree_on(state, other, access_set) implies task(
            state,
        ) == task(other) by {
            assert(values_agree_on(inputs, other, access_set));
        }
    }
    lemma_sequential_output_at(log.initial, log.tasks, i as int);
    let writes = serial_outputs(log)[i as int].writes;
    assert forall|o: ObjId| #[trigger] access_set.contains(o) implies state_after(log, i + 1).get(o)
        == apply_writes(inputs, writes).get(o) by {
        lemma_apply_writes_get(inputs, writes, o);
        lemma_apply_writes_get(state, writes, o);
    }
}

} // verus!
