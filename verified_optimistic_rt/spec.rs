//! Committed-execution predicates shared by the validator and serial refinement proof.
use super::speculation::Execution;
use crate::framework::spec::history::{sequential, TracedTask};
use crate::framework::spec::task::Task;
use crate::framework::store::OptimisticCommitStore;
use crate::framework::types::ObjId;
use vstd::prelude::*;

verus! {

/// Objects named by a read sequence.
pub open spec fn read_set(reads: Seq<ObjId>) -> ISet<ObjId> {
    ISet::new(|obj: ObjId| reads.contains(obj))
}

/// An execution as a trace: its reads with the values it observed, then its writes.
pub(super) open spec fn traced_task_of<T, V, R>(e: Execution<T, V, R>) -> TracedTask<V> {
    TracedTask {
        reads: e.reads().map_values(|o: ObjId| (o, e.input_state().get(o))),
        writes: e.writes(),
    }
}

pub(super) open spec fn history_of<T, V, R>(committed: Seq<Execution<T, V, R>>) -> Seq<
    TracedTask<V>,
> {
    committed.map_values(|e: Execution<T, V, R>| traced_task_of(e))
}

/// Each committed execution invoked its input task and returned its result.
/// Their history is sequential: each read observed the values left by the preceding commits.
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
        }
    &&& sequential(initial, history_of(committed))
}

} // verus!
