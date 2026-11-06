//! Speculate concurrently while validating and committing transactions in input order.
//!
//! All initial executions read the epoch-start store.
//! Commits stay in an epoch-local committed store until the epoch ends.
//! The validator retries stale executions against the committed prefix, then applies their writes.
//! Successful output connects each result to its execution and storage to the ordered commits.
//! An epoch returns an error only after a panic in a pool job or an input task.
//!
//! `runtime.rs` seals submitted tasks into epochs; `validator.rs` drives each epoch.
//! `spec.rs` projects committed executions to a history.
//! `refinement.rs` states the history and serial-result theorems.
#![verifier::deprecated_postcondition_mut_ref_style(true)]
use crate::framework::spec::history::{replay, TracedTask};
use crate::framework::spec::task::Task;
use crate::framework::store::{Optimistic, OptimisticCommitStore, StoreHandle};
use crate::framework::types::ObjId;
mod commit;
mod liveness;
mod refinement;
mod runtime;
mod spec;
mod speculation;
mod store;
mod validation;
mod validator;
mod workers;
pub use runtime::Runtime;
use spec::{committed_executions, history_of};
use speculation::Execution;
pub use speculation::{invoked_as, no_panic, ReadView};
use std::sync::Arc;
pub use store::InMemoryOptimisticStore;
pub use validator::run_epoch;
use validator::CommittedPrefix;
use vstd::prelude::*;
use workers::reclaim_store;

verus! {

/// Successful epoch output, with private evidence for committed executions.
#[verifier::reject_recursive_types(S)]
pub struct EpochOutput<S: OptimisticCommitStore, R, T> {
    pub store: StoreHandle<S, Optimistic>,
    pub results: Vec<R>,
    committed: Tracked<Seq<Execution<T, S::Value, R>>>,
}

impl<S: OptimisticCommitStore, R, T> EpochOutput<S, R, T> where T: Task<S::Value, Output = R> {
    pub closed spec fn result_values(&self) -> Seq<R> {
        self.results@
    }

    pub closed spec fn storage_values(&self) -> IMap<ObjId, S::Value> {
        self.store.values()
    }

    /// The committed executions as traces, in input order.
    pub closed spec fn history(&self) -> Seq<TracedTask<S::Value>> {
        history_of(self.committed@)
    }

    /// Every input task has one committed execution and its result.
    /// Storage holds the values after replaying their history.
    #[verifier::prophetic]
    pub closed spec fn completed(&self, tasks: Seq<T>, initial: IMap<ObjId, S::Value>) -> bool {
        &&& self.results.len() == tasks.len()
        &&& committed_executions::<S, T, R>(self.committed@, tasks, self.results@, initial)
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
fn finish_epoch<S: OptimisticCommitStore, R, T: Task<S::Value, Output = R>>(
    shared: Arc<StoreHandle<S, Optimistic>>,
    epoch_local_committed: &mut StoreHandle<S, Optimistic>,
    prefix: CommittedPrefix<S, R, T>,
    Ghost(tasks): Ghost<Seq<T>>,
) -> (out: EpochOutput<S, R, T>)
    requires
        prefix.results.len() == tasks.len(),
        prefix.wf(tasks, *shared, *old(epoch_local_committed)),
    ensures
        out.completed(tasks, (*shared).values()),
        out.result_values().len() == tasks.len(),
        epoch_local_committed.values() == IMap::<ObjId, S::Value>::empty(),
{
    // Verus does not check that the validator holds the last `Arc`; `reclaim_store` panics if not.
    let mut store = reclaim_store(shared);
    store.merge(epoch_local_committed);
    EpochOutput { store, results: prefix.results, committed: prefix.committed }
}

} // verus!
