//! The top-level result: a runtime finishes its tasks as if it ran their specifications in order.
//!
//! As in VNR's `NodeReplicatedT`, the statement is a trait; `theorems.rs` names both implementations.
#![cfg_attr(verus_keep_ghost, verus::trusted)]
use super::task::{sequential_outputs, values_after, TaskOutput, TaskSemantics};
use crate::framework::types::ObjId;
use vstd::prelude::*;

verus! {

/// A runtime whose `finish` completes `Pending` tasks with the results and stored values
/// of running their specifications one at a time, in the runtime's serial order.
/// `Pending` holds the tasks to run, or handles to tasks already spawned.
pub trait DeterministicRuntime<V, Pending> {
    /// Each task's result.
    type Result;

    /// What `finish` returns: the results and access to the stored values.
    type Done;

    /// `finish` may complete `pending`.
    spec fn ready(&self, pending: Pending) -> bool;

    /// Stored values before the pending tasks run.
    spec fn initial(&self, pending: Pending) -> IMap<ObjId, V>;

    /// Each pending task's specification, in serial order.
    spec fn tasks(&self, pending: Pending) -> Seq<TaskSemantics<V, Self::Result>>;

    /// Each task's result, in serial order.
    spec fn results(&self, done: Self::Done) -> Seq<Self::Result>;

    /// Stored values after the pending tasks run.
    spec fn values(&self, done: Self::Done) -> IMap<ObjId, V>;

    fn finish(&mut self, pending: Pending) -> (done: Self::Done)
        requires
            old(self).ready(pending),
        ensures
            ({
                let initial = old(self).initial(pending);
                let outputs = sequential_outputs(initial, old(self).tasks(pending));
                &&& self.results(done) == outputs.map_values(
                    |o: TaskOutput<V, Self::Result>| o.result,
                )
                &&& self.values(done) == values_after(initial, outputs)
            }),
    ;
}

/// Holds only where `X` implements the statement above; Verus checks that impl's `finish`.
pub open spec fn deterministic<V, Pending, X: DeterministicRuntime<V, Pending>>() -> bool {
    true
}

} // verus!
