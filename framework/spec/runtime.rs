//! The top-level result: a runtime finishes its tasks as if it ran them one at a time.
//!
//! The statement is a trait, so it names no runtime's internals: a runtime proves it by
//! implementing the trait, and Verus checks that implementation's `finish` and `lemma_live`
//! against it.
#![cfg_attr(verus_keep_ghost, verus::trusted)]
use super::liveness::{eventually_complete, Jobs};
use super::task::{
    sequential_outputs, task_never_panics, task_semantics, values_after, Task, TaskOutput,
};
use crate::framework::store::CommitStore;
use crate::framework::types::ObjId;
use vstd::prelude::*;

verus! {

/// No job submitted to any pool panics, including its factory, its future, the verified code it
/// runs, and the pool code that runs them.
pub uninterp spec fn pool_never_panics() -> bool;

/// No pool job panics, and no task panics.
pub open spec fn nothing_panics<T>(tasks: Seq<T>) -> bool {
    pool_never_panics() && forall|i: int|
        0 <= i < tasks.len() ==> task_never_panics(#[trigger] tasks[i])
}

/// Runs tasks on a store of type `S`, possibly concurrently, with the effect of running them one at
/// a time in order.
pub trait DeterministicRuntime<S: CommitStore, T: Task<S::Value>> {
    /// Submitted tasks, in order.
    spec fn tasks(&self) -> Seq<T>;

    /// The store's state before the first task.
    spec fn init_state(&self) -> IMap<ObjId, S::Value>;

    /// The store's state after `finish`.
    spec fn final_state(&self) -> IMap<ObjId, S::Value>;

    /// The well-formedness invariant: physical fields with spec view.
    spec fn wf(&self) -> bool;

    /// The jobs that `finish` joins: job `k` is the one it joins `k`-th, and job `p` awaits job
    /// `q` only if `awaits(p, q)`.
    spec fn jobs(&self) -> Jobs;

    /// Every run in the environment reaches a step where `finish` has joined all tasks.
    /// `finish` returns at that step if its loops terminate, which Verus checks, and its trusted
    /// calls return.
    proof fn lemma_live(&self)
        requires
            self.wf(),
        ensures
            self.jobs().count == self.tasks().len(),
            eventually_complete(self.jobs()),
    ;

    /// Returns each task's result as if run one at a time, or a panic's message.
    fn finish(&mut self) -> (out: Result<Vec<T::Output>, String>)
        requires
            old(self).wf(),
        ensures
            nothing_panics(old(self).tasks()) ==> out is Ok,
            out matches Ok(results) ==> ({
                let serial = sequential_outputs(
                    old(self).init_state(),
                    task_semantics(old(self).tasks()),
                );
                &&& results@ == serial.map_values(|o: TaskOutput<S::Value, T::Output>| o.result)
                &&& self.final_state() == values_after(old(self).init_state(), serial)
            }),
    ;
}

/// Holds only if `X` implements `DeterministicRuntime`.
pub open spec fn deterministic<
    S: CommitStore,
    T: Task<S::Value>,
    X: DeterministicRuntime<S, T>,
>() -> bool {
    true
}

} // verus!
