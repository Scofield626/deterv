//! Facts compose independently of owner hints, placement, delay, or duplicate delivery.
use super::spec::*;
use crate::framework::proof::sequential::lemma_access_count_take;
use crate::framework::proof::task::{lemma_apply_writes_get, lemma_task_value_refinement};
use crate::framework::spec::task::*;
use crate::framework::types::ObjId;
use vstd::prelude::*;

verus! {

pub proof fn lemma_step<V, R>(log: Log<V, R>, n: int)
    requires
        log_wf(log),
        0 <= n < log.tasks.len(),
    ensures
        state(log, n + 1) == apply_writes(state(log, n), log.tasks[n](state(log, n)).writes),
        forall|o: ObjId| #[trigger]
            version(log, n + 1, o) == version(log, n, o)
                + if log.transactions[n].access_set.contains(o) {
                1nat
            } else {
                0nat
            },
{
    assert(log.tasks.take(n + 1).drop_last() =~= log.tasks.take(n));
    assert(log.transactions.take(n + 1).drop_last() =~= log.transactions.take(n));
    let prefix = sequential_outputs(log.initial, log.tasks.take(n));
    let out = log.tasks[n](values_after(log.initial, prefix));
    assert(sequential_outputs(log.initial, log.tasks.take(n + 1)) == prefix.push(out));
    assert(prefix.push(out).drop_last() =~= prefix);
    assert(values_after(log.initial, prefix.push(out)) == apply_writes(
        values_after(log.initial, prefix),
        out.writes,
    ));
}

/// If the per-object version did not advance, no task wrote that object.
pub proof fn lemma_same_version<V, R>(log: Log<V, R>, a: int, b: int, o: ObjId)
    requires
        log_wf(log),
        0 <= a <= b <= log.tasks.len(),
        version(log, a, o) == version(log, b, o),
    ensures
        state(log, a).get(o) == state(log, b).get(o),
    decreases b - a,
{
    if a < b {
        lemma_step(log, b - 1);
        lemma_access_count_take(log.transactions.take(b - 1), a, o);
        assert(log.transactions.take(b - 1).take(a) =~= log.transactions.take(a));
        assert(!log.transactions[b - 1].access_set.contains(o));
        lemma_same_version(log, a, b - 1, o);
        lemma_apply_writes_get(state(log, b - 1), log.tasks[b - 1](state(log, b - 1)).writes, o);
    }
}

/// `value` is independent of the prefix selected by its choice expression.
pub proof fn lemma_named_value<V, R>(log: Log<V, R>, n: int, o: ObjId)
    requires
        log_wf(log),
        0 <= n <= log.tasks.len(),
    ensures
        known_version(log, o, version(log, n, o)),
        value(log, o, version(log, n, o)) == state(log, n).get(o),
{
    let v = version(log, n, o);
    assert(known_version(log, o, v));
    let p = choose|p: int| 0 <= p <= log.tasks.len() && version(log, p, o) == v;
    if p <= n {
        lemma_same_version(log, p, n, o);
    } else {
        lemma_same_version(log, n, p, o);
    }
}

pub proof fn lemma_export<V, R>(
    log: Log<V, R>,
    store: Map<ObjId, Copy<V>>,
    request: Map<ObjId, nat>,
)
    requires
        store_inv(log, store),
    ensures
        reply_fact(log, export(store, request)),
        forall|o: ObjId| #[trigger]
            export(store, request).contains_key(o) ==> export(store, request)[o].version
                == request[o],
{
}

pub proof fn lemma_import<V, R>(log: Log<V, R>, store: Map<ObjId, Copy<V>>, o: ObjId, copy: Copy<V>)
    requires
        store_inv(log, store),
        fact(log, o, copy),
    ensures
        store_inv(log, install(store, o, copy)),
        store.contains_key(o) ==> install(store, o, copy)[o].version >= store[o].version,
{
}

/// Even copies gathered at different times agree with the sequential inputs when
/// checked against the primary's assignments. No notification is a premise.
pub proof fn lemma_checked_inputs<V, R>(
    log: Log<V, R>,
    i: int,
    copies: Map<ObjId, Copy<V>>,
    inputs: IMap<ObjId, V>,
)
    requires
        log_wf(log),
        0 <= i < log.tasks.len(),
        store_inv(log, copies),
        forall|o: ObjId| #[trigger]
            log.transactions[i].access_set.contains(o) ==> {
                &&& copies.contains_key(o)
                &&& copies[o].version == version(log, i, o)
                &&& inputs.get(o) == copies[o].value
            },
    ensures
        values_agree_on(inputs, state(log, i), log.transactions[i].access_set),
{
    assert forall|o: ObjId| #[trigger]
        log.transactions[i].access_set.contains(o) implies inputs.get(o) == state(log, i).get(
        o,
    ) by {
        lemma_named_value(log, i, o);
    }
}

/// A real task creates facts at +1. Reads outside its declared set are disallowed.
pub proof fn lemma_execute<V, R>(log: Log<V, R>, i: int, inputs: IMap<ObjId, V>, o: ObjId)
    requires
        log_wf(log),
        0 <= i < log.tasks.len(),
        log.transactions[i].access_set.contains(o),
        values_agree_on(inputs, state(log, i), log.transactions[i].access_set),
        reads_determine_output(log.tasks[i], inputs, log.transactions[i].access_set),
    ensures
        fact(
            log,
            o,
            Copy {
                version: version(log, i, o) + 1,
                value: apply_writes(inputs, log.tasks[i](inputs).writes).get(o),
            },
        ),
{
    lemma_step(log, i);
    lemma_named_value(log, i + 1, o);
    assert(log.tasks[i](inputs) == log.tasks[i](state(log, i)));
    lemma_apply_writes_get(inputs, log.tasks[i](inputs).writes, o);
    lemma_apply_writes_get(state(log, i), log.tasks[i](inputs).writes, o);
}

/// The reference prefix is fixed by G. Derive the framework's record-relative
/// input agreement, then invoke its existing value refinement theorem.
pub proof fn lemma_cluster_results<V, R>(log: Log<V, R>, records: Seq<TaskExecution<V, R>>)
    requires
        log_wf(log),
        records.len() <= log.tasks.len(),
        forall|i: int|
            #![trigger records[i]]
            0 <= i < records.len() ==> {
                &&& records[i].output == log.tasks[i](records[i].inputs)
                &&& reads_determine_output(log.tasks[i], records[i].inputs, records[i].reads)
                &&& values_agree_on(records[i].inputs, state(log, i), records[i].reads)
            },
    ensures
        execution_outputs(records) == sequential_outputs(
            log.initial,
            log.tasks.take(records.len() as int),
        ),
    decreases records.len(),
{
    if records.len() > 0 {
        lemma_cluster_results(log, records.drop_last());
        assert forall|i: int| 0 <= i < records.len() implies {
            let record = #[trigger] records[i];
            &&& record.output == log.tasks.take(records.len() as int)[i](record.inputs)
            &&& reads_determine_output(
                log.tasks.take(records.len() as int)[i],
                record.inputs,
                record.reads,
            )
            &&& values_agree_on(
                record.inputs,
                values_after(log.initial, execution_outputs(records.take(i))),
                record.reads,
            )
        } by {
            if i < records.len() - 1 {
                lemma_cluster_results(log, records.take(i));
            } else {
                assert(records.take(i) =~= records.drop_last());
            }
        }
    }
    lemma_task_value_refinement(log.initial, log.tasks.take(records.len() as int), records);
}

} // verus!
