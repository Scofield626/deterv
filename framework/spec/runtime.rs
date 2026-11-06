//! The top-level result: a runtime finishes its tasks as if it ran them one at a time.
//!
//! The statement is a trait, so it names no runtime's internals: a runtime proves it by
//! implementing the trait, and Verus checks that implementation's `finish` against it.
#![cfg_attr(verus_keep_ghost, verus::trusted)]
use super::task::{sequential_outputs, task_semantics, values_after, Task, TaskOutput};
use crate::framework::types::ObjId;
use vstd::prelude::*;

verus! {

/// Runs tasks, possibly concurrently, with the effect of running them one at a time in order.
pub trait DeterministicRuntime<V, T: Task<V>> {
    /// Submitted tasks, in order.
    spec fn tasks(&self) -> Seq<T>;

    /// State before the first task.
    spec fn init_state(&self) -> IMap<ObjId, V>;

    /// State after `finish`.
    spec fn final_state(&self) -> IMap<ObjId, V>;

    /// The well-formedness invariant: physical fields with spec view.
    spec fn wf(&self) -> bool;

    /// Returns each task's result as if run one at a time; panics if a task panics.
    fn finish(&mut self) -> (results: Vec<T::Output>)
        requires
            old(self).wf(),
        ensures
            ({
                let serial = sequential_outputs(
                    old(self).init_state(),
                    task_semantics(old(self).tasks()),
                );
                &&& results@ == serial.map_values(|o: TaskOutput<V, T::Output>| o.result)
                &&& self.final_state() == values_after(old(self).init_state(), serial)
            }),
    ;
}

/// Holds only if `X` implements `DeterministicRuntime`.
pub open spec fn deterministic<V, T: Task<V>, X: DeterministicRuntime<V, T>>() -> bool {
    true
}

} // verus!
