//! Committed-execution predicates shared by the validator and serial refinement proof.
use super::speculation::{Execution, ReadView};
use crate::framework::spec::history::{sequential, TracedTask};
use crate::framework::store::OptimisticCommitStore;
use crate::framework::types::ObjId;
use vstd::prelude::*;

verus! {

/// An execution as a trace: its reads with the values it observed, then its writes.
pub(super) open spec fn traced_task_of<F, V, R>(e: Execution<F, V, R>) -> TracedTask<V> {
    TracedTask {
        reads: e.reads().map_values(|o: ObjId| (o, e.input_state().get(o))),
        writes: e.writes(),
    }
}

pub(super) open spec fn history_of<F, V, R>(committed: Seq<Execution<F, V, R>>) -> Seq<
    TracedTask<V>,
> {
    committed.map_values(|e: Execution<F, V, R>| traced_task_of(e))
}

/// Each committed execution invoked its input task and returned its result.
/// Their history is sequential: each read observed the values left by the preceding commits.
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
        }
    &&& sequential(initial, history_of(committed))
}

} // verus!
