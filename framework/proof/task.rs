//! Conditional refinement of task executions to sequential value semantics.
use crate::framework::spec::task::*;
use crate::framework::store::write_data_objs;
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
        assert(execution_outputs(executions) =~= execution_outputs(prefix).push(
            executions.last().output,
        ));
    }
}

/// After `writes`, `obj` holds its last write, or its old value if unwritten.
pub proof fn lemma_apply_writes_get<V>(values: IMap<ObjId, V>, writes: Seq<(ObjId, V)>, obj: ObjId)
    ensures
        apply_writes(values, writes).get(obj) == if write_data_objs(writes).contains(obj) {
            apply_writes(IMap::empty(), writes).get(obj)
        } else {
            values.get(obj)
        },
        write_data_objs(writes).contains(obj) ==> apply_writes(values, writes).contains_key(obj),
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
