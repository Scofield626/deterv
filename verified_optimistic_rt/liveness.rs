//! Compose epoch completion with serial results in the top-level `DeterministicRuntime` statement.
//!
//! `Runtime::finish` seals the in-flight epoch and returns its results.
//! Verus proves what a returning `finish` produces, not that it returns.
use super::runtime::Runtime;
use super::{run_epoch, EpochOutput};
use crate::framework::spec::runtime::DeterministicRuntime;
use crate::framework::spec::task::Task;
use crate::framework::store::OptimisticCommitStore;
use crate::framework::types::*;
use crate::verified_rt::pool::propagate_panic;
use vstd::prelude::*;

verus! {

impl<'a, S, T> DeterministicRuntime<S::Value, T> for Runtime<'a, S, T> where
    S: OptimisticCommitStore + 'static,
    S::Value: 'static,
    T: Task<S::Value> + Send + 'static,
    T::Output: Send + 'static,
 {
    /// The in-flight epoch's tasks.
    open spec fn tasks(&self) -> Seq<T> {
        self.inflight_tasks()
    }

    /// The store's values, which the in-flight epoch starts from.
    open spec fn init_state(&self) -> IMap<ObjId, S::Value> {
        self.store_values()
    }

    /// The store's values; `finish` leaves its result there.
    open spec fn final_state(&self) -> IMap<ObjId, S::Value> {
        self.store_values()
    }

    open spec fn wf(&self) -> bool {
        self.epoch_local_empty()
    }

    /// Run the in-flight epoch; the next task starts a new one from the final state.
    /// Eventual return also needs fair execution and terminating tasks, storage, and trusted
    /// operations.
    fn finish(&mut self) -> (results: Vec<T::Output>)
        ensures
            self.wf(),
            self.tasks() == Seq::<T>::empty(),
    {
        let mut epoch = Vec::new();
        core::mem::swap(&mut epoch, &mut self.inflight);
        let ghost (input, initial) = (epoch@, self.store_values());
        match run_epoch(&mut self.store, &mut self.epoch_local_committed, self.pool, epoch) {
            Ok(output) => {
                proof {
                    output.lemma_serial_results(input, initial);
                }
                let EpochOutput { results, .. } = output;
                results
            },
            Err(error) => propagate_panic(error),
        }
    }
}

} // verus!
