//! One handle for an optimistic run: the pool, the store, the epoch-local committed store, and the
//! in-flight epoch.
//!
//! `submit` queues each task in the in-flight epoch; once the epoch holds `epoch_size` tasks, it
//! seals and runs. `finish` and the other `DeterministicRuntime` items are in `liveness.rs`, so the
//! fields and the views they read are `pub(super)`.
use crate::framework::spec::runtime::DeterministicRuntime;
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
#[verifier::reject_recursive_types(T)]
pub struct Runtime<'a, S: OptimisticCommitStore, T: Task<S::Value>> {
    pub(super) pool: &'a TrustedPool,
    /// Shared read-only with the workers while an epoch runs; it changes only when one seals.
    pub(super) store: Arc<StoreHandle<S, Optimistic>>,
    pub(super) epoch_local_committed: StoreHandle<S, Optimistic>,
    pub(super) epoch_size: usize,
    /// The tasks of the epoch that has not sealed.
    pub(super) inflight: Vec<T>,
}

impl<'a, S, T> Runtime<'a, S, T> where
    S: OptimisticCommitStore + 'static,
    S::Value: 'static,
    T: Task<S::Value> + Send + 'static,
    T::Output: Send + 'static,
 {
    pub open(super) spec fn inflight_tasks(&self) -> Seq<T> {
        self.inflight@
    }

    pub open(super) spec fn store_values(&self) -> IMap<ObjId, S::Value> {
        (*self.store).values()
    }

    pub open(super) spec fn epoch_local_empty(&self) -> bool {
        self.epoch_local_committed.values() == IMap::<ObjId, S::Value>::empty()
    }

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
    pub fn submit(&mut self, task: T) -> (sealed: Option<Vec<T::Output>>)
        requires
            old(self).wf(),
        ensures
            self.wf(),
            match sealed {
                None => self.tasks() == old(self).tasks().push(task) && self.init_state() == old(
                    self,
                ).init_state(),
                Some(results) => {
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

} // verus!
