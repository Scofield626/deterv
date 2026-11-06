//! Conditional refinement of task executions to sequential value semantics.
use crate::framework::spec::task::*;
use crate::framework::store::{write_data_objs, CommitStore, ReadWrite, StoreHandle};
use crate::framework::types::{AuthorityId, ObjId, SeqNum};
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

/// An object's value after `writes` is its last write, or its earlier value if `writes` skips it.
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
        // `writes` writes `obj` exactly when its prefix or its last write does.
        assert(write_data_objs(writes).contains(obj) <==> write_data_objs(prefix).contains(obj)
            || writes.last().0 == obj) by {
            if write_data_objs(writes).contains(obj) && writes.last().0 != obj {
                let i = choose|i: int| 0 <= i < writes.len() && #[trigger] writes[i].0 == obj;
                assert(prefix[i].0 == obj);
            }
            if write_data_objs(prefix).contains(obj) {
                let i = choose|i: int| 0 <= i < prefix.len() && #[trigger] prefix[i].0 == obj;
                assert(writes[i].0 == obj);
            }
            if writes.last().0 == obj {
                assert(writes[writes.len() - 1].0 == obj);
            }
        }
    }
}

/// Each object with a version holds its value at that version.
pub proof fn lemma_values_at_get<S: CommitStore>(
    store: StoreHandle<S, ReadWrite>,
    auth_ids: IMap<ObjId, AuthorityId>,
    versions: IMap<ObjId, SeqNum>,
    obj: ObjId,
)
    ensures
        store.values_at(auth_ids, versions).get(obj) == if versions.contains_key(obj) {
            store.value_at(auth_ids[obj], obj, versions[obj])
        } else {
            None
        },
{
}

/// Maps with the same entries are equal.
pub proof fn lemma_get_ext<V>(left: IMap<ObjId, V>, right: IMap<ObjId, V>)
    requires
        forall|obj: ObjId| #[trigger] left.get(obj) == right.get(obj),
    ensures
        left == right,
{
    assert forall|obj: ObjId| #[trigger] left.contains_key(obj) == right.contains_key(obj) by {
        assert(left.get(obj) == right.get(obj));
    }
    assert(left =~= right) by {
        assert forall|obj: ObjId| #[trigger] left.contains_key(obj) implies left[obj]
            == right[obj] by {
            assert(left.get(obj) == right.get(obj));
        }
    }
}

} // verus!
