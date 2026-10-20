//! Task value semantics, independent of a scheduler or storage implementation.
use crate::framework::types::ObjId;
use vstd::prelude::*;

verus! {

pub type TaskOutput<V, R> = (R, Seq<(ObjId, V)>);

/// Immutable task parameters belong in this fixed specification function.
pub type TaskSemantics<V, R> = spec_fn(IMap<ObjId, V>) -> TaskOutput<V, R>;

/// A mathematical record of one completed invocation, not storage application evidence.
pub struct TaskExecution<V, R> {
    pub inputs: IMap<ObjId, V>,
    pub reads: ISet<ObjId>,
    pub output: TaskOutput<V, R>,
}

/// Missing objects compare as `None`, separately from any stored value.
pub open spec fn agrees_on<V>(
    left: IMap<ObjId, V>,
    right: IMap<ObjId, V>,
    objects: ISet<ObjId>,
) -> bool {
    forall|object: ObjId| #[trigger]
        objects.contains(object) ==> left.get(object) == right.get(object)
}

/// Changing values outside these reads cannot change this invocation's result or ordered writes.
/// A runtime must retain every read that affects the task's behavior.
pub open spec fn reads_determine_output<V, R>(
    task: TaskSemantics<V, R>,
    inputs: IMap<ObjId, V>,
    reads: ISet<ObjId>,
) -> bool {
    forall|other: IMap<ObjId, V>| #[trigger]
        agrees_on(inputs, other, reads) ==> task(inputs) == task(other)
}

pub open spec fn execution_outputs<V, R>(executions: Seq<TaskExecution<V, R>>) -> Seq<
    TaskOutput<V, R>,
> {
    executions.map(|i: int, execution: TaskExecution<V, R>| execution.output)
}

/// Apply an ordered write sequence; the last write to an object wins.
pub open spec fn apply_writes<V>(values: IMap<ObjId, V>, writes: Seq<(ObjId, V)>) -> IMap<ObjId, V>
    decreases writes.len(),
{
    if writes.len() == 0 {
        values
    } else {
        let last = writes[writes.len() - 1];
        apply_writes(values, writes.drop_last()).insert(last.0, last.1)
    }
}

/// Apply the returned batches in task order, retaining duplicate-key write order.
pub open spec fn apply_outputs<V, R>(
    initial: IMap<ObjId, V>,
    outputs: Seq<TaskOutput<V, R>>,
) -> IMap<ObjId, V>
    decreases outputs.len(),
{
    if outputs.len() == 0 {
        initial
    } else {
        apply_writes(apply_outputs(initial, outputs.drop_last()), outputs.last().1)
    }
}

/// Run each task specification on the values left by the preceding specifications.
pub open spec fn sequential_outputs<V, R>(
    initial: IMap<ObjId, V>,
    tasks: Seq<TaskSemantics<V, R>>,
) -> Seq<TaskOutput<V, R>>
    decreases tasks.len(),
{
    if tasks.len() == 0 {
        Seq::empty()
    } else {
        let prefix = sequential_outputs(initial, tasks.drop_last());
        prefix.push(tasks.last()(apply_outputs(initial, prefix)))
    }
}

/// The runtime supplies invocation contracts, read coverage, and agreement with prior writes.
/// The logical prefix does not require the physical store to equal a prefix during execution.
pub open spec fn valid_executions<V, R>(
    initial: IMap<ObjId, V>,
    tasks: Seq<TaskSemantics<V, R>>,
    executions: Seq<TaskExecution<V, R>>,
) -> bool {
    &&& tasks.len() == executions.len()
    &&& forall|i: int|
        0 <= i < executions.len() ==> {
            let execution = #[trigger] executions[i];
            &&& execution.output == tasks[i](execution.inputs)
            &&& reads_determine_output(tasks[i], execution.inputs, execution.reads)
            &&& agrees_on(
                execution.inputs,
                apply_outputs(initial, execution_outputs(executions.take(i))),
                execution.reads,
            )
        }
}

/// Valid task invocations produce the reference results and exact ordered write batches.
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

} // verus!
