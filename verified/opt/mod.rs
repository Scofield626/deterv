//! Speculate concurrently while validating and committing transactions in input order.
//!
//! All initial executions read the epoch-start store.
//! Commits stay in an epoch-local committed store until the epoch ends.
//! The validator retries stale executions against the committed prefix, then applies their writes.
//! A successful epoch connects each result to its execution and the store to the ordered commits.
//! An epoch returns an error only after a panic in a pool job or an input task.
//!
//! `runtime.rs` seals submitted tasks into epochs; `validator.rs` drives each epoch.
//! `spec.rs` projects committed executions to a history.
//! `refinement.rs` states the history and serial-result theorems.
#![verifier::deprecated_postcondition_mut_ref_style(true)]
use crate::framework::spec::history::TracedTask;
use crate::framework::spec::task::Task;
use crate::framework::store::OptimisticCommitStore;
use crate::framework::types::ObjId;
pub mod commit_progress;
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
pub use speculation::{invoked_as, ReadView};
pub use store::InMemoryOptimisticStore;
pub use validator::run_epoch;
use vstd::prelude::*;

verus! {

spec fn count_attempts<F, V, R>(executions: Seq<Execution<F, V, R>>) -> nat
    decreases executions.len(),
{
    if executions.len() == 0 {
        0
    } else {
        count_attempts(executions.drop_last()) + executions.last().attempts()
    }
}

/// Committed results with private evidence for their executions; `run_epoch` extends it one commit at a time.
pub struct EpochOutput<S: OptimisticCommitStore, R, T> {
    pub results: Vec<R>,
    committed: Tracked<Seq<Execution<T, S::Value, R>>>,
}

impl<S: OptimisticCommitStore, R, T> EpochOutput<S, R, T> where T: Task<S::Value, Output = R> {
    pub closed spec fn result_values(&self) -> Seq<R> {
        self.results@
    }

    /// The committed executions as traces, in input order.
    pub closed spec fn history(&self) -> Seq<TracedTask<S::Value>> {
        history_of(self.committed@)
    }

    /// Every input task has one committed execution and its result.
    #[verifier::prophetic]
    pub closed spec fn completed(&self, tasks: Seq<T>, initial: IMap<ObjId, S::Value>) -> bool {
        &&& self.results.len() == tasks.len()
        &&& committed_executions::<S, T, R>(self.committed@, tasks, self.results@, initial)
    }

    /// Budgeted attempts through commit, including discarded speculation.
    pub closed spec fn attempts(&self, i: int) -> nat
        recommends
            0 <= i < self.result_values().len(),
    {
        self.committed@[i].attempts()
    }

    pub closed spec fn total_attempts(&self) -> nat {
        count_attempts(self.committed@)
    }

    pub fn results(&self) -> (results: &Vec<R>)
        ensures
            results@ == self.result_values(),
    {
        &self.results
    }
}

} // verus!
