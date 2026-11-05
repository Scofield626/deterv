//! Sequential-history lemmas, proved once for every runtime.
use crate::framework::spec::history::*;
use crate::framework::spec::task::{apply_writes, values_after, TaskOutput};
use crate::framework::types::ObjId;
use vstd::prelude::*;

verus! {

/// Appending a transaction leaves the values after every old prefix unchanged.
proof fn lemma_prefix_state_unchanged_by_append<V>(
    initial: IMap<ObjId, V>,
    log: Seq<Txn<V>>,
    t: Txn<V>,
    n: int,
)
    requires
        0 <= n <= log.len(),
    ensures
        replay(initial, log.push(t), n) == replay(initial, log, n),
    decreases n,
{
    if n > 0 {
        lemma_prefix_state_unchanged_by_append(initial, log, t, n - 1);
    }
}

/// Appending a transaction that observed the current values keeps the history sequential.
pub proof fn lemma_append<V>(initial: IMap<ObjId, V>, log: Seq<Txn<V>>, t: Txn<V>)
    requires
        sequential(initial, log),
        txn_ok(replay(initial, log, log.len() as int), t),
    ensures
        sequential(initial, log.push(t)),
        replay(initial, log.push(t), log.len() + 1int) == apply_writes(
            replay(initial, log, log.len() as int),
            t.writes,
        ),
{
    assert forall|i: int| 0 <= i < log.push(t).len() implies txn_ok(
        #[trigger] replay(initial, log.push(t), i),
        log.push(t)[i],
    ) by {
        lemma_prefix_state_unchanged_by_append(initial, log, t, i);
    }
    lemma_prefix_state_unchanged_by_append(initial, log, t, log.len() as int);
}

/// `replay` and `values_after` agree on a prefix whose outputs apply the same write batches.
pub proof fn lemma_replay_values_after<V, R>(
    initial: IMap<ObjId, V>,
    log: Seq<Txn<V>>,
    outputs: Seq<TaskOutput<V, R>>,
)
    requires
        forall|k: int| 0 <= k < outputs.len() ==> #[trigger] outputs[k].writes == log[k].writes,
    ensures
        replay(initial, log, outputs.len() as int) == values_after(initial, outputs),
    decreases outputs.len(),
{
    if outputs.len() > 0 {
        lemma_replay_values_after(initial, log, outputs.drop_last());
    }
}

} // verus!
