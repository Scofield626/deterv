//! Compose epoch completion with serial results for callers that supply both contracts.
//!
//! This executable theorem calls the validator through `run_epoch`.
//! Verus proves its returning result; eventual return needs the assumptions in `docs/verus-tcb.md`.
use super::{does_not_panic, run_epoch, EpochOutput};
use crate::framework::spec::task::{
    sequential_outputs, task_semantics, values_after, Task, TaskOutput,
};
use crate::framework::store::{Optimistic, OptimisticCommitStore, StoreHandle};
use crate::framework::types::*;
use crate::verified_rt::pool::{no_pool_job_panics, TrustedPool};
use vstd::prelude::*;

verus! {

/// Run an epoch whose returning result completes every task and equals serial execution.
/// No-panic hypotheses establish success; the task contracts establish serial results.
/// Eventual return also needs fair execution and terminating callbacks, storage, and trusted operations.
pub fn run_epoch_to_completion<
    S: OptimisticCommitStore + 'static,
    R: Send + 'static,
    T: Task<S::Value, Output = R> + Send + 'static,
>(
    store: StoreHandle<S, Optimistic>,
    epoch_local_committed: &mut StoreHandle<S, Optimistic>,
    pool: &TrustedPool,
    tasks: Vec<T>,
) -> (output: EpochOutput<S, R, T>) where S::Value: 'static
    requires
        old(epoch_local_committed).values() == IMap::<ObjId, S::Value>::empty(),
        no_pool_job_panics(),
        forall|j: int| 0 <= j < tasks.len() ==> does_not_panic(#[trigger] tasks@[j]),
    ensures
        output.completed(tasks@, store.values()),
        output.result_values() == sequential_outputs(
            store.values(),
            task_semantics(tasks@),
        ).map_values(|o: TaskOutput<S::Value, R>| o.result),
        output.storage_values() == values_after(
            store.values(),
            sequential_outputs(store.values(), task_semantics(tasks@)),
        ),
        epoch_local_committed.values() == IMap::<ObjId, S::Value>::empty(),
{
    let ghost input = tasks@;
    let ghost initial = store.values();
    let output = run_epoch(store, epoch_local_committed, pool, tasks).unwrap();
    proof {
        output.lemma_serial_results(input, initial);
    }
    output
}

} // verus!
