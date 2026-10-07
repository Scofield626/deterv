//! Task behavior contracts consumed by the worker and retained at successful joins.
use super::store::{CommitStore, TaskStore};
use super::types::ObjId;
use vstd::imap::IMap;
use vstd::prelude::*;

verus! {

pub type TaskInputs<V> = IMap<ObjId, Option<V>>;

pub type TaskOutput<V, T> = (T, Seq<(ObjId, V)>);

pub type TaskSemantics<V, T> = spec_fn(TaskInputs<V>) -> TaskOutput<V, T>;

/// An application may prove this contract or supply an audited trusted implementation.
pub trait TaskBody<S: CommitStore, T>: Sized {
    spec fn callable(&self, view: &TaskStore<S>) -> bool;

    spec fn accepts(&self, inputs: TaskInputs<S::Value>, output: TaskOutput<S::Value, T>) -> bool;

    fn run(self, view: &TaskStore<S>) -> (out: (T, Vec<(ObjId, S::Value)>))
        requires
            self.callable(view),
        ensures
            self.accepts(view.inputs(), (out.0, out.1@)),
    ;
}

// Ordinary callbacks retain the existing protocol guarantee without a value claim.
impl<S: CommitStore, T, F: FnOnce(&TaskStore<S>) -> (T, Vec<(ObjId, S::Value)>)> TaskBody<
    S,
    T,
> for F {
    open spec fn callable(&self, view: &TaskStore<S>) -> bool {
        self.requires((view,))
    }

    open spec fn accepts(
        &self,
        inputs: TaskInputs<S::Value>,
        output: TaskOutput<S::Value, T>,
    ) -> bool {
        true
    }

    fn run(self, view: &TaskStore<S>) -> (out: (T, Vec<(ObjId, S::Value)>)) {
        self(view)
    }
}

/// A callback bound to one fixed function of its declared inputs.
/// Immutable task parameters are captured in the specification function.
#[verifier::reject_recursive_types(S)]
#[verifier::reject_recursive_types(F)]
#[verifier::reject_recursive_types(T)]
pub struct DeterministicTask<S: CommitStore, F, T> {
    body: F,
    semantics: Ghost<TaskSemantics<S::Value, T>>,
}

impl<S: CommitStore, T, F: FnOnce(&TaskStore<S>) -> (T, Vec<(ObjId, S::Value)>)> DeterministicTask<
    S,
    F,
    T,
> {
    pub closed spec fn semantics(&self) -> TaskSemantics<S::Value, T> {
        self.semantics@
    }

    pub fn new(body: F, Ghost(semantics): Ghost<TaskSemantics<S::Value, T>>) -> (task: Self)
        requires
            forall|view: &TaskStore<S>| body.requires((view,)),
            forall|view: &TaskStore<S>, out: (T, Vec<(ObjId, S::Value)>)| #[trigger]
                body.ensures((view,), out) ==> (out.0, out.1@) == semantics(view.inputs()),
        ensures
            task.semantics() == semantics,
            forall|view: &TaskStore<S>| task.callable(view),
    {
        Self { body, semantics: Ghost(semantics) }
    }
}

impl<S: CommitStore, T, F: FnOnce(&TaskStore<S>) -> (T, Vec<(ObjId, S::Value)>)> TaskBody<
    S,
    T,
> for DeterministicTask<S, F, T> {
    closed spec fn callable(&self, view: &TaskStore<S>) -> bool {
        self.body.requires((view,)) && forall|out: (T, Vec<(ObjId, S::Value)>)| #[trigger]
            self.body.ensures((view,), out) ==> (out.0, out.1@) == (self.semantics())(view.inputs())
    }

    open spec fn accepts(
        &self,
        inputs: TaskInputs<S::Value>,
        output: TaskOutput<S::Value, T>,
    ) -> bool {
        output == (self.semantics())(inputs)
    }

    fn run(self, view: &TaskStore<S>) -> (out: (T, Vec<(ObjId, S::Value)>)) {
        (self.body)(view)
    }
}

} // verus!
