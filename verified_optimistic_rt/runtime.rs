//! One handle for an optimistic run: the pool, the store, the epoch-local committed store, and the
//! in-flight epoch.
//!
//! `submit` queues each task in the in-flight epoch; once the epoch holds `epoch_size` tasks, it
//! seals and runs. `finish` and the other `DeterministicRuntime` items are in `liveness.rs`, so the
//! fields and the views they read are `pub(super)`.
use super::{run_epoch, EpochOutput};
use crate::framework::proof::task::{lemma_sequential_outputs_append, lemma_values_after_append};
use crate::framework::spec::runtime::DeterministicRuntime;
use crate::framework::spec::task::{
    sequential_outputs, task_semantics, values_after, Task, TaskOutput,
};
use crate::framework::store::{Optimistic, OptimisticCommitStore, StoreHandle};
use crate::framework::types::*;
use crate::verified_rt::pool::{propagate_panic, TrustedPool};
use vstd::prelude::*;

verus! {

/// No sealed tasks leave no results and the initial values.
pub(super) proof fn lemma_nothing_sealed<V, T: Task<V>>(init: IMap<ObjId, V>)
    ensures
        ({
            let serial = sequential_outputs(init, task_semantics(Seq::<T>::empty()));
            &&& serial.map_values(|o: TaskOutput<V, T::Output>| o.result) == Seq::<T::Output>::empty()
            &&& values_after(init, serial) == init
        }),
{
    assert(sequential_outputs(init, task_semantics(Seq::<T>::empty())).map_values(
        |o: TaskOutput<V, T::Output>| o.result,
    ) =~= Seq::<T::Output>::empty());
}

/// Runs submitted tasks in epochs of `epoch_size`, committing each epoch through an epoch-local
/// committed store that it empties.
#[verifier::reject_recursive_types(S)]
#[verifier::reject_recursive_types(T)]
pub struct Runtime<'a, S: OptimisticCommitStore, T: Task<S::Value>> {
    pub(super) pool: &'a TrustedPool,
    /// `None` only while an epoch runs.
    pub(super) store: Option<StoreHandle<S, Optimistic>>,
    pub(super) epoch_local_committed: StoreHandle<S, Optimistic>,
    pub(super) epoch_size: usize,
    /// The tasks of the epoch that has not sealed.
    pub(super) inflight: Vec<T>,
    /// The results of the sealed epochs, in submission order.
    pub(super) results: Vec<T::Output>,
    /// The tasks of the sealed epochs, and the store's values before the first of them.
    pub(super) sealed: Ghost<Seq<T>>,
    pub(super) init: Ghost<IMap<ObjId, S::Value>>,
}

impl<'a, S, T> Runtime<'a, S, T> where
    S: OptimisticCommitStore + 'static,
    S::Value: 'static,
    T: Task<S::Value> + Send + 'static,
    T::Output: Send + 'static,
 {
    /// The tasks submitted since the last `finish`: the sealed ones, then the in-flight ones.
    pub open(super) spec fn submitted_tasks(&self) -> Seq<T> {
        self.sealed@ + self.inflight@
    }

    /// The store's values before the first submitted task.
    pub open(super) spec fn start_values(&self) -> IMap<ObjId, S::Value> {
        self.init@
    }

    pub open(super) spec fn store_values(&self) -> IMap<ObjId, S::Value> {
        self.store->Some_0.values()
    }

    /// The epoch-local committed store is empty, and the sealed epochs left the serial results
    /// and store values of their tasks.
    pub open(super) spec fn sealed_serial(&self) -> bool {
        let serial = sequential_outputs(self.init@, task_semantics(self.sealed@));
        &&& self.store is Some
        &&& self.epoch_local_committed.values() == IMap::<ObjId, S::Value>::empty()
        &&& self.results@ == serial.map_values(|o: TaskOutput<S::Value, T::Output>| o.result)
        &&& self.store_values() == values_after(self.init@, serial)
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
        let ghost init = store.values();
        proof {
            lemma_nothing_sealed::<S::Value, T>(init);
        }
        Runtime {
            pool,
            store: Some(store),
            epoch_local_committed,
            epoch_size,
            inflight: Vec::new(),
            results: Vec::new(),
            sealed: Ghost(Seq::empty()),
            init: Ghost(init),
        }
    }

    /// Queue `task` in the in-flight epoch, and run the epoch once it holds `epoch_size` tasks.
    pub fn submit(&mut self, task: T)
        requires
            old(self).wf(),
        ensures
            self.wf(),
            self.tasks() == old(self).tasks().push(task),
            self.init_state() == old(self).init_state(),
    {
        self.inflight.push(task);
        if self.inflight.len() >= self.epoch_size {
            self.seal();
        }
    }

    /// Run the in-flight epoch from the store and append its results.
    pub(super) fn seal(&mut self)
        requires
            old(self).wf(),
        ensures
            self.wf(),
            self.inflight@ == Seq::<T>::empty(),
            self.tasks() == old(self).tasks(),
            self.init_state() == old(self).init_state(),
    {
        let mut epoch = Vec::new();
        core::mem::swap(&mut epoch, &mut self.inflight);
        let store = self.store.take().unwrap();
        let ghost (sealed, input, mid) = (self.sealed@, epoch@, store.values());
        let ghost head = sequential_outputs(self.init@, task_semantics(sealed));
        let ghost tail = sequential_outputs(mid, task_semantics(input));
        match run_epoch(store, &mut self.epoch_local_committed, self.pool, epoch) {
            Ok(output) => {
                proof {
                    output.lemma_serial_results(input, mid);
                    // The sealed tasks, then this epoch's, run serially from the initial values.
                    lemma_sequential_outputs_append(
                        self.init@,
                        task_semantics(sealed),
                        task_semantics(input),
                    );
                    lemma_values_after_append(self.init@, head, tail);
                    assert(task_semantics(sealed + input) =~= task_semantics(sealed)
                        + task_semantics(input));
                }
                let EpochOutput { store, mut results, .. } = output;
                self.results.append(&mut results);
                self.store = Some(store);
                self.sealed = Ghost(sealed + input);
                assert(self.results@ =~= (head + tail).map_values(
                    |o: TaskOutput<S::Value, T::Output>| o.result,
                ));
            },
            Err(error) => propagate_panic(error),
        }
    }
}

} // verus!
