//! Conditional refinement of task executions to sequential value semantics.
use crate::framework::spec::task::*;
use crate::framework::store::objs_of;
use crate::framework::types::ObjId;
use vstd::prelude::*;

verus! {

/// Valid task executions produce the reference results and exact ordered write batches.
/// A runtime must separately connect these records to its actual callbacks and storage operations.
pub proof fn lemma_task_value_refinement<V, R>(
    initial: IMap<ObjId, V>,
    tasks: Seq<TaskSemantics<V, R>>,
    executions: Seq<TaskExecution<V, R>>,
)
    requires
        valid_executions(initial, tasks, executions),
    ensures
        execution_outputs(executions) == sequential_outputs(initial, tasks),
    decreases executions.len(),
{
    if executions.len() > 0 {
        let prefix = executions.drop_last();
        assert forall|i: int| 0 <= i < prefix.len() implies #[trigger] prefix.take(i)
            == executions.take(i) by {};
        lemma_task_value_refinement(initial, tasks.drop_last(), prefix);
    }
}

/// Each task has one sequential output: its semantics on the values that the outputs before it
/// leave, and its writes give the values after it.
pub proof fn lemma_sequential_output_at<V, R>(
    initial: IMap<ObjId, V>,
    tasks: Seq<TaskSemantics<V, R>>,
    i: int,
)
    ensures
        sequential_outputs(initial, tasks).len() == tasks.len(),
        0 <= i < tasks.len() ==> {
            let outputs = sequential_outputs(initial, tasks);
            let before = values_after(initial, outputs.take(i));
            &&& outputs[i] == tasks[i](before)
            &&& values_after(initial, outputs.take(i + 1)) == apply_writes(
                before,
                outputs[i].writes,
            )
        },
    decreases tasks.len(),
{
    if tasks.len() > 0 {
        let prefix = sequential_outputs(initial, tasks.drop_last());
        lemma_sequential_output_at(initial, tasks.drop_last(), i);
        if 0 <= i < tasks.len() {
            let outputs = sequential_outputs(initial, tasks);
            assert(outputs.take(i + 1).drop_last() =~= outputs.take(i));
            if i < tasks.len() - 1 {
                assert(outputs.take(i) =~= prefix.take(i));
            } else {
                assert(outputs.take(i) =~= prefix);
            }
        }
    }
}

/// After `writes`, `obj` holds its last write, or its old value if unwritten.
pub proof fn lemma_apply_writes_get<V>(values: IMap<ObjId, V>, writes: Seq<(ObjId, V)>, obj: ObjId)
    ensures
        apply_writes(values, writes).get(obj) == if objs_of(writes).contains(obj) {
            apply_writes(IMap::empty(), writes).get(obj)
        } else {
            values.get(obj)
        },
        objs_of(writes).contains(obj) ==> apply_writes(values, writes).contains_key(obj),
    decreases writes.len(),
{
    if writes.len() > 0 {
        let prefix = writes.drop_last();
        lemma_apply_writes_get(values, prefix, obj);
        lemma_apply_writes_get(IMap::empty(), prefix, obj);
        assert(forall|i: int| 0 <= i < prefix.len() ==> #[trigger] writes[i] == prefix[i]);
    }
}

} // verus!
