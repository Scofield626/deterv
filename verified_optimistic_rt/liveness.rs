//! Compose epoch completion with serial results in the top-level `DeterministicRuntime` statement.
//!
//! `Runtime::finish` seals the in-flight epoch and returns the results of every sealed epoch.
//! Verus proves what a returning `finish` produces, not that it returns.
use super::runtime::{lemma_nothing_sealed, Runtime};
use crate::framework::spec::runtime::DeterministicRuntime;
use crate::framework::spec::task::Task;
use crate::framework::store::OptimisticCommitStore;
use crate::framework::types::*;
use vstd::prelude::*;

verus! {

impl<'a, S, T> DeterministicRuntime<S::Value, T> for Runtime<'a, S, T> where
    S: OptimisticCommitStore + 'static,
    S::Value: 'static,
    T: Task<S::Value> + Send + 'static,
    T::Output: Send + 'static,
 {
    open spec fn tasks(&self) -> Seq<T> {
        self.submitted_tasks()
    }

    open spec fn init_state(&self) -> IMap<ObjId, S::Value> {
        self.start_values()
    }

    /// The store's values; `finish` leaves its result there.
    open spec fn final_state(&self) -> IMap<ObjId, S::Value> {
        self.store_values()
    }

    open spec fn wf(&self) -> bool {
        self.sealed_serial()
    }

    /// Run the in-flight epoch; the next submitted task starts from the final state.
    /// Eventual return also needs fair execution and terminating tasks, storage, and trusted
    /// operations.
    fn finish(&mut self) -> (results: Vec<T::Output>)
        ensures
            self.wf(),
            self.tasks() == Seq::<T>::empty(),
            self.init_state() == self.final_state(),
    {
        self.seal();
        let mut results = Vec::new();
        core::mem::swap(&mut results, &mut self.results);
        self.sealed = Ghost(Seq::empty());
        self.init = Ghost(self.store_values());
        proof {
            lemma_nothing_sealed::<S::Value, T>(self.init@);
        }
        results
    }
}

} // verus!
