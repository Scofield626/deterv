//! Committed-execution predicates shared by the validator and serial refinement proof.
use super::speculation::Execution;
use crate::framework::spec::task::{values_after, values_agree_on, Task, TaskOutput};
use crate::framework::store::OptimisticCommitStore;
use crate::framework::types::ObjId;
use vstd::prelude::*;

verus! {

/// Objects named by a read sequence.
pub(super) open spec fn read_set(reads: Seq<ObjId>) -> ISet<ObjId> {
    ISet::new(|obj: ObjId| reads.contains(obj))
}

/// Each execution's result and ordered writes.
pub(super) open spec fn committed_outputs<T, V, R>(committed: Seq<Execution<T, V, R>>) -> Seq<
    TaskOutput<V, R>,
> {
    committed.map_values(
        |e: Execution<T, V, R>| TaskOutput { result: e.result(), writes: e.writes() },
    )
}

/// Values after applying each execution's writes in input order.
pub(super) open spec fn apply_committed<T, V, R>(
    values: IMap<ObjId, V>,
    committed: Seq<Execution<T, V, R>>,
) -> IMap<ObjId, V> {
    values_after(values, committed_outputs(committed))
}

/// Each committed execution read the values left by the preceding commits.
/// Its `values_agree_on` clause is the input-agreement invariant: read objects hold prefix values.
#[verifier::prophetic]
pub(super) open spec fn committed_executions<
    S: OptimisticCommitStore,
    T: Task<S::Value, Output = R>,
    R,
>(
    committed: Seq<Execution<T, S::Value, R>>,
    tasks: Seq<T>,
    results: Seq<R>,
    initial: IMap<ObjId, S::Value>,
) -> bool {
    &&& committed.len() == results.len()
    &&& committed.len() <= tasks.len()
    &&& forall|j: int|
        0 <= j < committed.len() ==> {
            let e = #[trigger] committed[j];
            &&& e.invoked::<S>()
            &&& e.task() == tasks[j]
            &&& e.task_id() == j
            &&& e.result() == results[j]
            &&& values_agree_on(
                e.input_state(),
                apply_committed(initial, committed.take(j)),
                read_set(e.reads()),
            )
        }
}

} // verus!
