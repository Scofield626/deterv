//! Compose epoch completion with serial results in the top-level `DeterministicRuntime` statement.
//!
//! `Runtime::finish` runs one epoch over the submitted tasks through `run_epoch`.
//! Verus proves its returning result; eventual return needs the assumptions in `docs/verus-tcb.md`.
use super::{run_epoch, EpochOutput};
use crate::framework::spec::runtime::DeterministicRuntime;
use crate::framework::spec::task::Task;
use crate::framework::store::{Optimistic, OptimisticCommitStore, StoreHandle};
use crate::framework::types::*;
use crate::verified_rt::pool::{propagate_panic, TrustedPool};
use vstd::prelude::*;

verus! {

/// Runs submitted tasks in epochs on a pool, committing each epoch through an epoch-local
/// committed store that it empties.
#[verifier::reject_recursive_types(S)]
#[verifier::reject_recursive_types(T)]
pub struct Runtime<'a, S: OptimisticCommitStore, T> {
    pool: &'a TrustedPool,
    /// `None` only while `finish` runs an epoch.
    store: Option<StoreHandle<S, Optimistic>>,
    epoch_local_committed: StoreHandle<S, Optimistic>,
    queue: Vec<T>,
}

impl<'a, S, T> Runtime<'a, S, T> where
    S: OptimisticCommitStore + 'static,
    S::Value: 'static,
    T: Task<S::Value> + Send + 'static,
    T::Output: Send + 'static,
 {
    /// Run epochs on `pool` from `store`; `epoch_local_committed` shares no state with `store`.
    pub fn new(
        pool: &'a TrustedPool,
        store: StoreHandle<S, Optimistic>,
        epoch_local_committed: StoreHandle<S, Optimistic>,
    ) -> (rt: Self)
        requires
            epoch_local_committed.values() == IMap::<ObjId, S::Value>::empty(),
        ensures
            rt.wf(),
            rt.tasks() == Seq::<T>::empty(),
            rt.init_state() == store.values(),
    {
        Runtime { pool, store: Some(store), epoch_local_committed, queue: Vec::new() }
    }

    /// Queue `task` for the next epoch.
    pub fn submit(&mut self, task: T)
        requires
            old(self).wf(),
        ensures
            self.wf(),
            self.tasks() == old(self).tasks().push(task),
            self.init_state() == old(self).init_state(),
    {
        self.queue.push(task);
    }
}

impl<'a, S, T> DeterministicRuntime<S::Value, T> for Runtime<'a, S, T> where
    S: OptimisticCommitStore + 'static,
    S::Value: 'static,
    T: Task<S::Value> + Send + 'static,
    T::Output: Send + 'static,
 {
    closed spec fn tasks(&self) -> Seq<T> {
        self.queue@
    }

    /// The store's values; `finish` leaves its result there.
    closed spec fn init_state(&self) -> IMap<ObjId, S::Value> {
        self.store->Some_0.values()
    }

    closed spec fn final_state(&self) -> IMap<ObjId, S::Value> {
        self.store->Some_0.values()
    }

    closed spec fn wf(&self) -> bool {
        &&& self.store is Some
        &&& self.epoch_local_committed.values() == IMap::<ObjId, S::Value>::empty()
    }

    /// Run one epoch over the submitted tasks; the next epoch starts from its final state.
    /// Eventual return also needs fair execution and terminating tasks, storage, and trusted
    /// operations.
    fn finish(&mut self) -> (results: Vec<T::Output>)
        ensures
            self.wf(),
            self.tasks() == Seq::<T>::empty(),
            self.init_state() == self.final_state(),
    {
        let mut tasks = Vec::new();
        core::mem::swap(&mut tasks, &mut self.queue);
        let store = self.store.take().unwrap();
        let ghost input = tasks@;
        let ghost initial = store.values();
        match run_epoch(store, &mut self.epoch_local_committed, self.pool, tasks) {
            Ok(output) => {
                proof {
                    output.lemma_serial_results(input, initial);
                }
                let EpochOutput { store, results, .. } = output;
                self.store = Some(store);
                results
            },
            Err(error) => propagate_panic(error),
        }
    }
}

} // verus!
