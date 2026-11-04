//! Task value semantics and the task contract, independent of a scheduler or storage.
#![cfg_attr(verus_keep_ghost, verus::trusted)]
use crate::framework::types::ObjId;
use vstd::prelude::*;

verus! {

/// A task's returned result and its ordered writes.
pub struct TaskOutput<V, R> {
    pub result: R,
    pub writes: Seq<(ObjId, V)>,
}

/// Immutable task parameters belong in this fixed specification function.
pub type TaskSemantics<V, R> = spec_fn(IMap<ObjId, V>) -> TaskOutput<V, R>;

/// Read access for one task invocation.
/// Each read returns the view's value, leaves the values unchanged, and records its object.
pub trait TaskView {
    type Value;

    /// The values the task may read.
    spec fn values(&self) -> IMap<ObjId, Self::Value>;

    /// Objects read so far, in order, including repeated reads and absent objects.
    spec fn reads(&self) -> Seq<ObjId>;

    fn get(&mut self, object: ObjId) -> (value: Option<Self::Value>)
        ensures
            value == old(self).values().get(object),
            self.values() == old(self).values(),
            self.reads() == old(self).reads().push(object),
    ;
}

/// A task pairs its specification with code that follows it.
/// Immutable task parameters live in `self`; both runtimes run the same task type.
pub trait Task<V> {
    type Output;

    spec fn semantics(&self) -> TaskSemantics<V, Self::Output>;

    /// Return `semantics` of the view's values; the objects read must determine that output.
    /// Verus checks this for verified tasks; otherwise it is the deterministic-task assumption.
    fn run<View: TaskView<Value = V>>(&self, view: &mut View) -> (out: (
        Self::Output,
        Vec<(ObjId, V)>,
    ))
        ensures
            self.semantics()(old(view).values()).result == out.0,
            self.semantics()(old(view).values()).writes == out.1@,
            reads_determine_output(self.semantics(), old(view).values(), read_set(view.reads())),
    ;
}

/// Each task's specification, in order.
pub open spec fn task_semantics<V, T: Task<V>>(tasks: Seq<T>) -> Seq<TaskSemantics<V, T::Output>> {
    tasks.map_values(|task: T| task.semantics())
}

/// Objects named by a read sequence.
pub open spec fn read_set(reads: Seq<ObjId>) -> ISet<ObjId> {
    ISet::new(|obj: ObjId| exists|i: int| 0 <= i < reads.len() && #[trigger] reads[i] == obj)
}

/// A mathematical record of one completed invocation, not storage application evidence.
pub struct TaskExecution<V, R> {
    pub inputs: IMap<ObjId, V>,
    pub reads: ISet<ObjId>,
    pub output: TaskOutput<V, R>,
}

/// Both value maps hold the same value at each object; missing objects compare as `None`.
pub open spec fn values_agree_on<V>(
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
        values_agree_on(inputs, other, reads) ==> task(inputs) == task(other)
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

/// Values after applying each output's writes in task order; duplicate-key writes keep their order.
pub open spec fn values_after<V, R>(
    initial: IMap<ObjId, V>,
    outputs: Seq<TaskOutput<V, R>>,
) -> IMap<ObjId, V>
    decreases outputs.len(),
{
    if outputs.len() == 0 {
        initial
    } else {
        apply_writes(values_after(initial, outputs.drop_last()), outputs.last().writes)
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
        prefix.push(tasks.last()(values_after(initial, prefix)))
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
            &&& values_agree_on(
                execution.inputs,
                values_after(initial, execution_outputs(executions.take(i))),
                execution.reads,
            )
        }
}

} // verus!
