//! Committed-execution predicates shared by the validator and serial refinement proof.
use super::speculation::{read_set, Execution, ReadView};
use crate::framework::spec::task::{values_after, values_agree_on, TaskOutput};
use crate::framework::store::OptimisticCommitStore;
use crate::framework::types::ObjId;
use vstd::prelude::*;

verus! {

/// Each execution's result and ordered writes.
pub(super) open spec fn committed_outputs<F, V, R>(committed: Seq<Execution<F, V, R>>) -> Seq<
    TaskOutput<V, R>,
> {
    committed.map_values(
        |e: Execution<F, V, R>| TaskOutput { result: e.result(), writes: e.writes() },
    )
}

/// Values after applying each execution's writes in input order.
pub(super) open spec fn apply_committed<F, V, R>(
    values: IMap<ObjId, V>,
    committed: Seq<Execution<F, V, R>>,
) -> IMap<ObjId, V> {
    values_after(values, committed_outputs(committed))
}

/// Each committed execution read the values left by the preceding commits.
/// Its `values_agree_on` clause is the input-agreement invariant: read objects hold prefix values.
#[verifier::prophetic]
pub(super) open spec fn committed_executions<
    S: OptimisticCommitStore,
    F: Fn(&mut ReadView<S>) -> (R, Vec<(ObjId, S::Value)>),
    R,
>(
    committed: Seq<Execution<F, S::Value, R>>,
    tasks: Seq<F>,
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
