//! Recorded execution evidence satisfies the callback contract.
use super::spec::{deterministic_optimistic_task, read_set};
use super::{Execution, ReadView};
use crate::framework::spec::task::{reads_determine_output, TaskSemantics};
use crate::framework::store::OptimisticCommitStore;
use crate::framework::types::ObjId;
use vstd::prelude::*;

verus! {

impl<F, V, R> Execution<F, V, R> {
    /// The recorded attempt's output and read set match `semantics` at its input values.
    pub(in crate::verified_optimistic_rt) proof fn lemma_matches_semantics<
        S: OptimisticCommitStore<Value = V>,
    >(self, semantics: TaskSemantics<V, R>) where F: Fn(&mut ReadView<S>) -> (R, Vec<(ObjId, V)>)
        requires
            self.invoked::<S>(),
            deterministic_optimistic_task::<S, F, R>(self.task(), semantics),
        ensures
            semantics(self.input_state()).result == self.result(),
            semantics(self.input_state()).writes == self.writes(),
            reads_determine_output(semantics, self.input_state(), read_set(self.reads())),
    {
    }
}

} // verus!
