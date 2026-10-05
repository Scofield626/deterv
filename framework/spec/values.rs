//! Value semantics for the conditional determinism argument.
//!
//! The evaluator includes a task's body and ordered application of its writes.
//! Runtime callbacks are not verified to implement this mathematical function.
use super::sequential::{last_accessor, lemma_last_accessor, Transaction};
use crate::framework::types::*;
use vstd::prelude::*;

verus! {

/// Post-access value of an object, given the task's full declared input map.
/// Fixed immutable inputs are captured by the evaluator and indexed by task ID.
/// An unwritten object keeps its input value; duplicate writes use the final write.
pub type TaskEvaluation<V> = spec_fn(TaskId, Map<ObjId, Option<V>>, ObjId) -> Option<V>;

/// Values observed by task position and object, independent of execution order.
/// This is a theorem parameter, not a history collected by the runtime.
pub type TaskInputs<V> = spec_fn(int, ObjId) -> Option<V>;

pub open spec fn initial_value<V>(initial: Map<ObjId, V>, obj: ObjId) -> Option<V> {
    if initial.contains_key(obj) {
        Some(initial[obj])
    } else {
        None
    }
}

pub open spec fn stored_value<V>(values: Map<ObjId, Option<V>>, obj: ObjId) -> Option<V> {
    if values.contains_key(obj) {
        values[obj]
    } else {
        None
    }
}

/// Sequential reference store, including `None` for absent accessed objects.
/// Objects outside each task's declared access set retain their previous values.
pub open spec fn reference_values<V>(
    log: Seq<Transaction>,
    initial: Map<ObjId, V>,
    evaluate: TaskEvaluation<V>,
) -> Map<ObjId, Option<V>>
    decreases log.len(),
{
    if log.len() == 0 {
        Map::new(|obj: ObjId| initial.contains_key(obj), |obj: ObjId| Some(initial[obj]))
    } else {
        let before = reference_values(log.drop_last(), initial, evaluate);
        let access = log.last().access_set;
        let reads = Map::new(
            |key: ObjId| access.contains(key),
            |key: ObjId| stored_value(before, key),
        );
        Map::new(
            |obj: ObjId| before.contains_key(obj) || access.contains(obj),
            |obj: ObjId|
                if access.contains(obj) {
                    evaluate(log.last().task_id, reads, obj)
                } else {
                    before[obj]
                },
        )
    }
}

pub open spec fn reference_value<V>(
    log: Seq<Transaction>,
    initial: Map<ObjId, V>,
    evaluate: TaskEvaluation<V>,
    obj: ObjId,
) -> Option<V> {
    stored_value(reference_values(log, initial, evaluate), obj)
}

pub open spec fn reference_inputs<V>(
    prefix: Seq<Transaction>,
    access: Set<ObjId>,
    initial: Map<ObjId, V>,
    evaluate: TaskEvaluation<V>,
) -> Map<ObjId, Option<V>> {
    Map::new(
        |obj: ObjId| access.contains(obj),
        |obj: ObjId| reference_value(prefix, initial, evaluate, obj),
    )
}

pub open spec fn observed_inputs<V>(log: Seq<Transaction>, inputs: TaskInputs<V>, i: int) -> Map<
    ObjId,
    Option<V>,
> {
    Map::new(|obj: ObjId| log[i].access_set.contains(obj), |obj: ObjId| inputs(i, obj))
}

/// Each read observes genesis or the preceding accessor's post-access value.
/// This premise does not assert equality with reference execution.
pub open spec fn predecessor_delivery<V>(
    log: Seq<Transaction>,
    initial: Map<ObjId, V>,
    evaluate: TaskEvaluation<V>,
    inputs: TaskInputs<V>,
) -> bool {
    forall|i: int, obj: ObjId|
        #![trigger inputs(i, obj)]
        0 <= i < log.len() && log[i].access_set.contains(obj) ==> inputs(i, obj)
            == match last_accessor(log.take(i), obj) {
            None => initial_value(initial, obj),
            Some(p) => evaluate(log[p].task_id, observed_inputs(log, inputs, p), obj),
        }
}

/// Value left by the last accessor after every task has completed.
/// Relating this expression to an actual store uses the faithful-storage contract.
pub open spec fn completed_value<V>(
    log: Seq<Transaction>,
    initial: Map<ObjId, V>,
    evaluate: TaskEvaluation<V>,
    inputs: TaskInputs<V>,
    obj: ObjId,
) -> Option<V> {
    match last_accessor(log, obj) {
        None => initial_value(initial, obj),
        Some(p) => evaluate(log[p].task_id, observed_inputs(log, inputs, p), obj),
    }
}

/// Unrelated reference tasks preserve the value left by the last accessor.
pub proof fn lemma_reference_last_accessor<V>(
    log: Seq<Transaction>,
    initial: Map<ObjId, V>,
    evaluate: TaskEvaluation<V>,
    obj: ObjId,
)
    ensures
        reference_value(log, initial, evaluate, obj) == match last_accessor(log, obj) {
            None => initial_value(initial, obj),
            Some(p) => evaluate(
                log[p].task_id,
                reference_inputs(log.take(p), log[p].access_set, initial, evaluate),
                obj,
            ),
        },
    decreases log.len(),
{
    broadcast use vstd::seq::group_seq_axioms;

    if log.len() > 0 {
        let prefix = log.drop_last();
        if log.last().access_set.contains(obj) {
            assert(prefix == log.take(log.len() as int - 1));
            let before = reference_values(prefix, initial, evaluate);
            assert(Map::new(
                |key: ObjId| log.last().access_set.contains(key),
                |key: ObjId| stored_value(before, key),
            ) =~= reference_inputs(prefix, log.last().access_set, initial, evaluate));
        } else {
            lemma_reference_last_accessor(prefix, initial, evaluate, obj);
            lemma_last_accessor(prefix, obj);
            if let Some(p) = last_accessor(prefix, obj) {
                assert(prefix[p] == log[p]);
                assert(prefix.take(p) =~= log.take(p));
            }
        }
    }
}

} // verus!
