//! Task semantics and the task contract, independent of a scheduler or storage.
//! A store state maps each object to its value; an absent object has none.
#![cfg_attr(verus_keep_ghost, verus::trusted)]
// Postconditions name a `&mut` argument's entry value with `old` and its exit value with `final`.
#![verifier::deprecated_postcondition_mut_ref_style(false)]
use crate::framework::types::ObjId;
use vstd::prelude::*;

verus! {

/// No execution of `task` panics, including its storage reads and the verified code they run.
/// Task termination is a separate liveness assumption.
pub uninterp spec fn task_never_panics<T>(task: T) -> bool;

/// A task's result and its ordered writes.
pub struct TaskOutput<V, R> {
    pub result: R,
    pub writes: Seq<(ObjId, V)>,
}

/// A task's output on each store state.
pub type TaskSemantics<V, R> = spec_fn(IMap<ObjId, V>) -> TaskOutput<V, R>;

/// One task execution's read access to a store state.
pub trait TaskView<V> {
    /// The store state that `get` reads.
    spec fn state(&self) -> IMap<ObjId, V>;

    /// A set holding every object read so far, including absent ones.
    spec fn reads(&self) -> ISet<ObjId>;

    /// Return `object`'s value in `state`, or `None` if it is absent, and record the read.
    fn get(&mut self, object: ObjId) -> (value: Option<V>)
        ensures
            value == old(self).state().get(object),
            final(self).state() == old(self).state(),
            final(self).reads() == old(self).reads().insert(object),
    ;
}

/// A deterministic task: its semantics, and code that computes them through any view.
/// Verus checks `run` for verified tasks; for unverified ones, it is an assumption.
pub trait Task<V> {
    /// The type of the result returned with the writes.
    type Output;

    /// The result and ordered writes when this task is invoked on store state `state`.
    /// In the serial reference, `state` is the store that the preceding tasks left.
    spec fn semantics(&self, state: IMap<ObjId, V>) -> TaskOutput<V, Self::Output>;

    /// Return the semantics of the view's state.
    /// Every state that agrees with it on the objects read has the same semantics.
    fn run<View: TaskView<V>>(&self, view: &mut View) -> (out: (Self::Output, Vec<(ObjId, V)>))
        ensures
            self.semantics(old(view).state()).result == out.0,
            self.semantics(old(view).state()).writes == out.1@,
            forall|other: IMap<ObjId, V>|
                values_agree_on(old(view).state(), other, final(view).reads())
                    ==> #[trigger] self.semantics(other) == self.semantics(old(view).state()),
    ;
}

/// Each task's semantics, in order.
pub open spec fn task_semantics<V, T: Task<V>>(tasks: Seq<T>) -> Seq<TaskSemantics<V, T::Output>> {
    tasks.map_values(|task: T| (|state: IMap<ObjId, V>| task.semantics(state)))
}

/// A mathematical record of one completed execution, not storage application evidence.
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
    forall|object: ObjId|
        #![trigger objects.contains(object)]
        #![trigger right.get(object)]
        objects.contains(object) ==> left.get(object) == right.get(object)
}

/// Changing values outside these reads cannot change this execution's result or ordered writes.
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

/// The runtime supplies execution contracts, read coverage, and agreement with prior writes.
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
