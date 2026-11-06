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

/// Applying outputs in two parts applies the second part to the values the first leaves.
pub proof fn lemma_values_after_append<V, R>(
    initial: IMap<ObjId, V>,
    first: Seq<TaskOutput<V, R>>,
    second: Seq<TaskOutput<V, R>>,
)
    ensures
        values_after(initial, first + second) == values_after(values_after(initial, first), second),
    decreases second.len(),
{
    if second.len() == 0 {
        assert(first + second =~= first);
    } else {
        lemma_values_after_append(initial, first, second.drop_last());
        assert((first + second).drop_last() =~= first + second.drop_last());
    }
}

/// Running tasks in two parts runs the second part from the values the first leaves.
pub proof fn lemma_sequential_outputs_append<V, R>(
    initial: IMap<ObjId, V>,
    first: Seq<TaskSemantics<V, R>>,
    second: Seq<TaskSemantics<V, R>>,
)
    ensures
        ({
            let head = sequential_outputs(initial, first);
            sequential_outputs(initial, first + second) == head + sequential_outputs(
                values_after(initial, head),
                second,
            )
        }),
    decreases second.len(),
{
    let head = sequential_outputs(initial, first);
    if second.len() == 0 {
        assert(first + second =~= first);
    } else {
        lemma_sequential_outputs_append(initial, first, second.drop_last());
        assert((first + second).drop_last() =~= first + second.drop_last());
        let tail = sequential_outputs(values_after(initial, head), second.drop_last());
        lemma_values_after_append(initial, head, tail);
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
