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
use workers::merge_exclusive;

verus! {

/// Successful epoch output, with private evidence for committed executions.
#[verifier::reject_recursive_types(S)]
pub struct EpochOutput<S: OptimisticCommitStore, R, T> {
    pub results: Vec<R>,
    committed: Tracked<Seq<Execution<T, S::Value, R>>>,
    /// The store's values once the epoch's commits are merged.
    storage: Ghost<IMap<ObjId, S::Value>>,
}

impl<S: OptimisticCommitStore, R, T> EpochOutput<S, R, T> where T: Task<S::Value, Output = R> {
    pub closed spec fn result_values(&self) -> Seq<R> {
        self.results@
    }

    pub closed spec fn storage_values(&self) -> IMap<ObjId, S::Value> {
        self.storage@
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
        &&& self.storage@ == replay(initial, self.history(), tasks.len() as int)
    }

    pub fn results(&self) -> (results: &Vec<R>)
        ensures
            results@ == self.result_values(),
    {
        &self.results
    }
}

/// Merge this epoch's commits into the store and package the epoch output.
fn finish_epoch<S: OptimisticCommitStore, R, T: Task<S::Value, Output = R>>(
    store: &mut Arc<StoreHandle<S, Optimistic>>,
    epoch_local_committed: &mut StoreHandle<S, Optimistic>,
    prefix: CommittedPrefix<S, R, T>,
    Ghost(tasks): Ghost<Seq<T>>,
) -> (out: EpochOutput<S, R, T>)
    requires
        prefix.results.len() == tasks.len(),
        prefix.wf(tasks, **old(store), *old(epoch_local_committed)),
    ensures
        out.completed(tasks, (**old(store)).values()),
        out.storage_values() == (**store).values(),
        out.result_values().len() == tasks.len(),
        epoch_local_committed.values() == IMap::<ObjId, S::Value>::empty(),
{
    // Verus does not check that the validator holds the last `Arc`; `merge_exclusive` panics if not.
    merge_exclusive(store, epoch_local_committed);
    EpochOutput {
        results: prefix.results,
        committed: prefix.committed,
        storage: Ghost((**store).values()),
    }
}

} // verus!
