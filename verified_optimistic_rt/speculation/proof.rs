//! Recorded execution evidence satisfies the task contract.
use super::{Execution, ReadView};
use crate::framework::spec::task::{reads_determine_output, Task, TaskView};
use crate::framework::store::OptimisticCommitStore;
use crate::framework::types::ObjId;
use crate::verified_optimistic_rt::spec::read_set;
use vstd::prelude::*;

verus! {

impl<T, V, R> Execution<T, V, R> {
    /// The recorded attempt's output and read set match the task's semantics at its input values.
    pub(in crate::verified_optimistic_rt) proof fn lemma_matches_semantics<
        S: OptimisticCommitStore<Value = V>,
    >(self) where T: Task<V, Output = R>
        requires
            self.invoked::<S>(),
        ensures
            self.task().semantics(self.input_state()).result == self.result(),
            self.task().semantics(self.input_state()).writes == self.writes(),
            reads_determine_output(
                |state| self.task().semantics(state),
                self.input_state(),
                read_set(self.reads()),
            ),
    {
        let (view, output) = choose|view: &mut ReadView<S>, output: (R, Vec<(ObjId, V)>)|
            {
                &&& #[trigger] call_ensures(T::run::<ReadView<S>>, (&self.task, view), output)
                &&& view.state() == self.input_state
                &&& view.reads@ == Seq::<ObjId>::empty()
                &&& final(view).reads@ == self.reads
                &&& output.0 == self.result
                &&& output.1@ == self.writes
            };
    }
}

} // verus!
