//! One handle for an optimistic run: the pool, the store, the epoch-local committed store, and the
//! in-flight epoch, with its `DeterministicRuntime` implementation.
//!
//! `submit` queues each task in the in-flight epoch; once the epoch holds `epoch_size` tasks, it
//! seals and runs. `finish` seals a partial epoch.
use super::{run_epoch, EpochOutput};
use crate::framework::proof::liveness::{acyclic, lemma_joins_all};
use crate::framework::spec::liveness::Jobs;
use crate::framework::spec::runtime::{no_panics, DeterministicRuntime};
use crate::framework::spec::task::{
    sequential_outputs, task_semantics, values_after, Task, TaskOutput,
};
use crate::framework::store::{Optimistic, OptimisticCommitStore, StoreHandle};
use crate::framework::types::*;
use crate::verified_rt::pool::TrustedPool;
use std::sync::Arc;
use vstd::prelude::*;

verus! {

/// Runs submitted tasks in epochs of `epoch_size`, committing each epoch through an epoch-local
/// committed store that it empties.
#[verifier::reject_recursive_types(S)]
pub struct Runtime<'a, S: OptimisticCommitStore, T: Task<S::Value>> {
    /// Workers that run speculative executions.
    pool: &'a TrustedPool,
    /// Object values; workers read it, and only sealing an epoch writes it.
    store: Arc<StoreHandle<S, Optimistic>>,
    /// The sealing epoch's commits, merged into `store` at its end; empty between epochs.
    epoch_local_committed: StoreHandle<S, Optimistic>,
    /// `submit` seals the in-flight epoch once it holds this many tasks.
    epoch_size: usize,
    /// The tasks of the epoch that has not sealed.
    inflight: Vec<T>,
}

impl<'a, S, T> Runtime<'a, S, T> where
    S: OptimisticCommitStore + 'static,
    S::Value: 'static,
    T: Task<S::Value> + Send + 'static,
    T::Output: Send + 'static,
 {
    /// Run epochs of `epoch_size` tasks on `pool` from `store`; `epoch_local_committed` shares no
    /// state with `store`.
    pub fn new(
        pool: &'a TrustedPool,
        store: StoreHandle<S, Optimistic>,
        epoch_local_committed: StoreHandle<S, Optimistic>,
        epoch_size: usize,
    ) -> (rt: Self)
        requires
            epoch_local_committed.values() == IMap::<ObjId, S::Value>::empty(),
        ensures
            rt.wf(),
            rt.tasks() == Seq::<T>::empty(),
            rt.init_state() == store.values(),
    {
        Runtime {
            pool,
            store: Arc::new(store),
            epoch_local_committed,
            epoch_size,
            inflight: Vec::new(),
        }
    }

    /// Queue `task` in the in-flight epoch; once the epoch holds `epoch_size` tasks, seal it and
    /// return its results, as `finish` does.
    pub fn submit(&mut self, task: T) -> (sealed: Option<Result<Vec<T::Output>, String>>)
        requires
            old(self).wf(),
        ensures
            self.wf(),
            match sealed {
                None => self.tasks() == old(self).tasks().push(task) && self.init_state() == old(
                    self,
                ).init_state(),
                Some(Err(_)) => !no_panics(old(self).tasks().push(task)),
                Some(Ok(results)) => {
                    let serial = sequential_outputs(
                        old(self).init_state(),
                        task_semantics(old(self).tasks().push(task)),
                    );
                    &&& results@ == serial.map_values(|o: TaskOutput<S::Value, T::Output>| o.result)
                    &&& self.init_state() == values_after(old(self).init_state(), serial)
                    &&& self.tasks() == Seq::<T>::empty()
                },
            },
    {
        self.inflight.push(task);
        if self.inflight.len() < self.epoch_size {
            None
        } else {
            Some(self.finish())
        }
    }
}

impl<'a, S, T> DeterministicRuntime<S, T> for Runtime<'a, S, T> where
    S: OptimisticCommitStore + 'static,
    S::Value: 'static,
    T: Task<S::Value> + Send + 'static,
    T::Output: Send + 'static,
 {
    /// The in-flight epoch's tasks.
    closed spec fn tasks(&self) -> Seq<T> {
        self.inflight@
    }

    /// The store's values, which the in-flight epoch starts from.
    closed spec fn init_state(&self) -> IMap<ObjId, S::Value> {
        self.store.values()
    }

    /// The store's values; `finish` leaves its result there.
    closed spec fn final_state(&self) -> IMap<ObjId, S::Value> {
        self.store.values()
    }

    /// The epoch-local committed store is empty between epochs.
    closed spec fn wf(&self) -> bool {
        self.epoch_local_committed.values() == IMap::<ObjId, S::Value>::empty()
    }

    /// Job `j` is the speculation of in-flight task `j`, which `run_epoch` joins `j`-th; a
    /// speculation awaits no other job.
    closed spec fn jobs(&self) -> Jobs {
        Jobs { count: self.inflight@.len(), waits: |p: int, q: int| false }
    }

    proof fn lemma_live(&self) {
        // A speculation awaits no other job, so each job awaits only earlier jobs.
        assert(acyclic(self.jobs()));
        lemma_joins_all(self.jobs());
    }

    /// Run the in-flight epoch; the next task starts a new one from the final state.
    fn finish(&mut self) -> (out: Result<Vec<T::Output>, String>)
        ensures
            self.wf(),
            self.tasks() == Seq::<T>::empty(),
            self.init_state() == self.final_state(),
    {
        let mut epoch = Vec::new();
        core::mem::swap(&mut epoch, &mut self.inflight);
        let ghost (input, initial) = (epoch@, self.init_state());
        match run_epoch(&mut self.store, &mut self.epoch_local_committed, self.pool, epoch) {
            Ok(output) => {
                proof {
                    output.lemma_serial_results(input, initial);
                }
                let EpochOutput { results, .. } = output;
                Ok(results)
            },
            Err(error) => {
                self.epoch_local_committed.clear();
                Err(error)
            },
        }
    }
}

} // verus!
