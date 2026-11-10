//! Lemmas about the serial reference functions; none mentions protocol state.
use super::spec::*;
use crate::framework::proof::task::lemma_apply_writes_get;
use crate::framework::spec::task::*;
use crate::framework::types::ObjId;
use vstd::prelude::*;

verus! {

/// The serial run has one output per transaction. Transaction `i`'s output is its semantics on
/// the state before it, and its writes give the state after it.
pub proof fn lemma_serial_output_at<V, R>(c: Constants<V, R>, i: nat)
    ensures
        serial_outputs(c).len() == c.log.len(),
        i < c.log.len() ==> {
            let output = serial_outputs(c)[i as int];
            &&& output == (c.log[i as int].semantics)(state_after(c, i))
            &&& state_after(c, i + 1) == apply_writes(state_after(c, i), output.writes)
        },
    decreases c.log.len(),
{
    if c.log.len() > 0 {
        let prefix = Constants { log: c.log.drop_last(), ..c };
        lemma_serial_output_at(prefix, i);
        let semantics = c.log.map_values(|t: Transaction<V, R>| t.semantics);
        assert(semantics.drop_last() =~= prefix.log.map_values(|t: Transaction<V, R>| t.semantics));
        if i < c.log.len() {
            let outputs = serial_outputs(c);
            assert(outputs.take(i as int + 1).drop_last() =~= outputs.take(i as int));
            if i < prefix.log.len() {
                assert(outputs.take(i as int) =~= serial_outputs(prefix).take(i as int));
            } else {
                assert(outputs.take(i as int) =~= serial_outputs(prefix));
            }
        }
    }
}

/// An object's version never decreases along the log.
proof fn lemma_version_monotone<V, R>(c: Constants<V, R>, n1: nat, n2: nat, o: ObjId)
    requires
        n1 <= n2,
    ensures
        version_after(c, n1, o) <= version_after(c, n2, o),
    decreases n2,
{
    if n1 < n2 {
        lemma_version_monotone(c, n1, (n2 - 1) as nat, o);
    }
}

/// An object's copies after two log prefixes are equal if their versions are, and the longer
/// prefix respects its access sets.
proof fn lemma_same_version_same_value<V, R>(c: Constants<V, R>, n1: nat, n2: nat, o: ObjId)
    requires
        n1 <= n2 <= c.log.len(),
        prefix_respects_access(c, n2),
        copy_after(c, n1, o).version == copy_after(c, n2, o).version,
    ensures
        copy_after(c, n1, o) == copy_after(c, n2, o),
    decreases n2,
{
    if n1 < n2 {
        let n = (n2 - 1) as nat;
        lemma_version_monotone(c, n1, n, o);
        lemma_same_version_same_value(c, n1, n, o);
        lemma_serial_output_at(c, n);
        lemma_apply_writes_get(state_after(c, n), serial_outputs(c)[n as int].writes, o);
    }
}

/// A serial copy of `o` at `o`'s version after the first `m` transactions holds `o`'s value
/// after them, if they respect their access sets and `m` is the whole log or transaction `m`
/// declares `o`.
pub proof fn lemma_serial_copy_value<V, R>(
    c: Constants<V, R>,
    o: ObjId,
    copy: ObjectCopy<V>,
    m: nat,
)
    requires
        m == c.log.len() || (m < c.log.len() && c.log[m as int].access_set.contains(o)),
        prefix_respects_access(c, m),
        is_serial_copy(c, o, copy),
        copy.version == version_after(c, m, o),
    ensures
        copy.value == state_after(c, m).get(o),
{
    // A prefix that leaves `o` at the copy's version has at most `m` transactions, because an
    // access by transaction `m` advances the version; it leaves `o` as the first `m` do.
    assert forall|n: nat|
        n <= c.log.len() && copy.version == #[trigger] copy_after(c, n, o).version implies n <= m
        && copy_after(c, n, o) == copy_after(c, m, o) by {
        if n > m {
            lemma_version_monotone(c, m + 1, n, o);
        }
        lemma_same_version_same_value(c, n, m, o);
    }
}

/// Let `inputs` agree with the state before transaction `i` on `i`'s access set. If `i`
/// respects its access set on `inputs`, it does on that state. If it does on that state, it
/// produces its serial output on `inputs`, and its writes leave its declared objects at their
/// values after `i`.
pub proof fn lemma_output_is_serial<V, R>(c: Constants<V, R>, i: nat, inputs: IMap<ObjId, V>)
    requires
        i < c.log.len(),
        values_agree_on(state_after(c, i), inputs, c.log[i as int].access_set),
    ensures
        respects_access(c.log[i as int], inputs) ==> respects_access(
            c.log[i as int],
            state_after(c, i),
        ),
        respects_access(c.log[i as int], state_after(c, i)) ==> {
            &&& (c.log[i as int].semantics)(inputs) == serial_outputs(c)[i as int]
            &&& values_agree_on(
                state_after(c, i + 1),
                apply_writes(inputs, serial_outputs(c)[i as int].writes),
                c.log[i as int].access_set,
            )
        },
{
    let (t, state) = (c.log[i as int], state_after(c, i));
    if respects_access(t, inputs) {
        assert(values_agree_on(inputs, state, t.access_set));
        assert forall|other: IMap<ObjId, V>| values_agree_on(state, other, t.access_set) implies (
        t.semantics)(state) == (t.semantics)(other) by {
            assert(values_agree_on(inputs, other, t.access_set));
        }
    }
    lemma_serial_output_at(c, i);
    let writes = serial_outputs(c)[i as int].writes;
    assert forall|o: ObjId| #[trigger] t.access_set.contains(o) implies state_after(c, i + 1).get(o)
        == apply_writes(inputs, writes).get(o) by {
        lemma_apply_writes_get(inputs, writes, o);
        lemma_apply_writes_get(state, writes, o);
    }
}

} // verus!
