//! Compose epoch completion with serial results in the top-level `DeterministicRuntime` statement.
//!
//! `Runtime::finish` calls the validator through `run_epoch`.
//! Verus proves its returning result; eventual return needs the assumptions in `docs/verus-tcb.md`.
use super::{no_panic, run_epoch, EpochOutput};
use crate::framework::spec::runtime::DeterministicRuntime;
use crate::framework::spec::task::{task_semantics, Task, TaskSemantics};
use crate::framework::store::{Optimistic, OptimisticCommitStore, StoreHandle};
use crate::framework::types::*;
use crate::verified_rt::pool::{no_pool_job_panics, TrustedPool};
use vstd::prelude::*;

verus! {

/// Runs epochs on a pool, committing each through an epoch-local committed store that it empties.
#[verifier::reject_recursive_types(S)]
pub struct Runtime<'a, S: OptimisticCommitStore> {
    pub pool: &'a TrustedPool,
    pub epoch_local_committed: StoreHandle<S, Optimistic>,
}

impl<'a, S, T> DeterministicRuntime<S::Value, (StoreHandle<S, Optimistic>, Vec<T>)> for Runtime<
    'a,
    S,
> where
    S: OptimisticCommitStore + 'static,
    S::Value: 'static,
    T: Task<S::Value> + Send + 'static,
    T::Output: Send + 'static,
 {
    type Result = T::Output;

    type Done = EpochOutput<S, T::Output, T>;

    /// No-panic hypotheses establish success; the task contracts establish serial results.
    open spec fn ready(&self, pending: (StoreHandle<S, Optimistic>, Vec<T>)) -> bool {
        &&& self.epoch_local_committed.values() == IMap::<ObjId, S::Value>::empty()
        &&& no_pool_job_panics()
        &&& forall|j: int| 0 <= j < pending.1.len() ==> no_panic(#[trigger] pending.1@[j])
    }

    open spec fn initial(&self, pending: (StoreHandle<S, Optimistic>, Vec<T>)) -> IMap<
        ObjId,
        S::Value,
    > {
        pending.0.values()
    }

    /// Each task's specification, in input order.
    open spec fn tasks(&self, pending: (StoreHandle<S, Optimistic>, Vec<T>)) -> Seq<
        TaskSemantics<S::Value, T::Output>,
    > {
        task_semantics(pending.1@)
    }

    open spec fn results(&self, done: EpochOutput<S, T::Output, T>) -> Seq<T::Output> {
        done.result_values()
    }

    open spec fn values(&self, done: EpochOutput<S, T::Output, T>) -> IMap<ObjId, S::Value> {
        done.storage_values()
    }

    /// Run one epoch whose returning result completes every task and equals serial execution.
    /// Eventual return also needs fair execution and terminating tasks, storage, and trusted
    /// operations.
    fn finish(&mut self, pending: (StoreHandle<S, Optimistic>, Vec<T>)) -> (output: EpochOutput<
        S,
        T::Output,
        T,
    >)
        ensures
            output.completed(pending.1@, pending.0.values()),
            self.epoch_local_committed.values() == IMap::<ObjId, S::Value>::empty(),
    {
        let (store, tasks) = pending;
        let ghost input = tasks@;
        let ghost initial = store.values();
        let output = run_epoch(store, &mut self.epoch_local_committed, self.pool, tasks).unwrap();
        proof {
            output.lemma_serial_results(input, initial);
        }
        output
    }
}

} // verus!
