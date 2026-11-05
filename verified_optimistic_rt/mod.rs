//! Speculate concurrently while validating and committing transactions in input order.
//!
//! All initial invocations read the epoch-start store.
//! Commits stay in an epoch-local committed store until the epoch ends.
//! The validator retries stale invocations against the committed prefix, then applies their writes.
//! Successful output connects each result to its invocation and storage to the ordered commits.
//! As transactions, the commits form a sequential history, for any callbacks.
//! An epoch returns an error only after a panic in a pool job or an input callback.
//!
//! `spec.rs` projects committed executions to that history; `validator.rs` drives the epoch.
//! `refinement.rs` states the history theorem and derives serial results from it.
#![verifier::deprecated_postcondition_mut_ref_style(true)]
use crate::framework::spec::history::{replay, Txn};
use crate::framework::store::{Optimistic, OptimisticCommitStore, StoreHandle};
use crate::framework::types::ObjId;
mod commit;
mod liveness;
mod refinement;
mod spec;
mod speculation;
mod store;
mod validation;
mod validator;
mod workers;
pub use liveness::run_epoch_to_completion;
use spec::{committed_executions, history_of};
use speculation::Execution;
pub use speculation::{
    deterministic_optimistic_task, does_not_panic, invoked_as, observed_txn, read_set, ReadView,
};
use std::sync::Arc;
pub use store::InMemoryOptimisticStore;
pub use validator::run_epoch;
use validator::CommittedPrefix;
use vstd::prelude::*;
use workers::reclaim_store;

verus! {

/// Successful epoch output, with private evidence for committed executions.
#[verifier::reject_recursive_types(S)]
pub struct EpochOutput<S: OptimisticCommitStore, R, F> {
    pub store: StoreHandle<S, Optimistic>,
    pub results: Vec<R>,
    committed: Tracked<Seq<Execution<F, S::Value, R>>>,
}

impl<S: OptimisticCommitStore, R, F> EpochOutput<S, R, F> where
    F: Fn(&mut ReadView<S>) -> (R, Vec<(ObjId, S::Value)>),
 {
    pub closed spec fn result_values(&self) -> Seq<R> {
        self.results@
    }

    pub closed spec fn storage_values(&self) -> IMap<ObjId, S::Value> {
        self.store.values()
    }

    /// The committed executions as transactions, in input order.
    pub closed spec fn history(&self) -> Seq<Txn<S::Value>> {
        history_of(self.committed@)
    }

    /// Every input task has one committed execution and its result.
    /// Storage holds the values after replaying their history.
    #[verifier::prophetic]
    pub closed spec fn completed(&self, tasks: Seq<F>, initial: IMap<ObjId, S::Value>) -> bool {
        &&& self.results.len() == tasks.len()
        &&& committed_executions::<S, F, R>(self.committed@, tasks, self.results@, initial)
        &&& self.store.values() == replay(initial, self.history(), tasks.len() as int)
    }

    pub fn results(&self) -> (results: &Vec<R>)
        ensures
            results@ == self.result_values(),
    {
        &self.results
    }

    /// Return storage, ready for another epoch.
    pub fn into_store(self) -> (store: StoreHandle<S, Optimistic>)
        ensures
            store.values() == self.storage_values(),
    {
        self.store
    }
}

/// Merge this epoch's commits into the reclaimed store and package the epoch output.
fn finish_epoch<
    S: OptimisticCommitStore,
    R,
    F: Fn(&mut ReadView<S>) -> (R, Vec<(ObjId, S::Value)>),
>(
    shared: Arc<StoreHandle<S, Optimistic>>,
    epoch_local_committed: &mut StoreHandle<S, Optimistic>,
    prefix: CommittedPrefix<S, R, F>,
    Ghost(tasks): Ghost<Seq<F>>,
) -> (out: EpochOutput<S, R, F>)
    requires
        prefix.results.len() == tasks.len(),
        prefix.wf(tasks, *shared, *old(epoch_local_committed)),
    ensures
        out.completed(tasks, (*shared).values()),
        out.result_values().len() == tasks.len(),
        epoch_local_committed.values() == IMap::<ObjId, S::Value>::empty(),
{
    // The last-owner argument is outside Verus; see `reclaim_store` and the TCB inventory.
    let mut store = reclaim_store(shared);
    store.merge(epoch_local_committed);
    EpochOutput { store, results: prefix.results, committed: prefix.committed }
}

} // verus!
