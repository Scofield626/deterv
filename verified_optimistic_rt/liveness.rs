//! Compose epoch completion with serial results for callers that supply both contracts.
//!
//! This executable theorem calls the validator through `run_epoch`.
//! Verus proves its returning result; eventual return needs the assumptions in `docs/verus-tcb.md`.
use super::{deterministic_optimistic_task, does_not_panic, run_epoch, EpochOutput, ReadView};
use crate::framework::spec::task::{sequential_outputs, values_after, TaskOutput, TaskSemantics};
use crate::framework::store::{Optimistic, OptimisticCommitStore, StoreHandle};
use crate::framework::types::*;
use crate::verified_rt::pool::{no_pool_job_panics, TrustedPool};
use vstd::prelude::*;

verus! {

/// Run an epoch whose returning result completes every task and equals serial execution.
/// No-panic hypotheses establish success; deterministic task contracts establish serial results.
/// Eventual return also needs fair execution and terminating callbacks, storage, and trusted operations.
pub fn run_epoch_to_completion<
    S: OptimisticCommitStore + 'static,
    R: Send + 'static,
    F: Fn(&mut ReadView<S>) -> (R, Vec<(ObjId, S::Value)>) + Send + 'static,
>(
    store: StoreHandle<S, Optimistic>,
    epoch_local_committed: &mut StoreHandle<S, Optimistic>,
    pool: &TrustedPool,
    tasks: Vec<F>,
    Ghost(semantics): Ghost<Seq<TaskSemantics<S::Value, R>>>,
) -> (output: EpochOutput<S, R, F>) where S::Value: 'static
    requires
        old(epoch_local_committed).values() == IMap::<ObjId, S::Value>::empty(),
        forall|j: int, view: &mut ReadView<S>|
            0 <= j < tasks.len() ==> #[trigger] tasks@[j].requires((view,)),
        no_pool_job_panics(),
        forall|j: int| 0 <= j < tasks.len() ==> does_not_panic(#[trigger] tasks@[j]),
        semantics.len() == tasks.len(),
        forall|j: int|
            0 <= j < tasks.len() ==> #[trigger] deterministic_optimistic_task::<S, F, R>(
                tasks@[j],
                semantics[j],
            ),
    ensures
        output.completed(tasks@, store.values()),
        output.result_values() == sequential_outputs(store.values(), semantics).map_values(
            |o: TaskOutput<S::Value, R>| o.result,
        ),
        output.storage_values() == values_after(
            store.values(),
            sequential_outputs(store.values(), semantics),
        ),
        epoch_local_committed.values() == IMap::<ObjId, S::Value>::empty(),
{
    let ghost input = tasks@;
    let ghost initial = store.values();
    let output = run_epoch(store, epoch_local_committed, pool, tasks).unwrap();
    proof {
        output.lemma_serial_results(input, initial, semantics);
    }
    output
}

} // verus!
