//! The no-panic assumption, the view definition, and the invocation a trace records.
use super::ReadView;
use crate::framework::spec::history::TracedTask;
use crate::framework::spec::task::{Task, TaskView};
use crate::framework::store::{Optimistic, OptimisticCommitStore, StoreHandle};
use crate::framework::types::ObjId;
use vstd::prelude::*;

verus! {

/// Values a view reads; a retry also sees objects this epoch committed in `epoch_local_committed`.
pub(in crate::verified_optimistic_rt) open spec fn view_values<S: OptimisticCommitStore>(
    store: StoreHandle<S, Optimistic>,
    epoch_local_committed: Option<&StoreHandle<S, Optimistic>>,
) -> IMap<ObjId, S::Value> {
    match epoch_local_committed {
        Some(epoch_local_committed) => store.layered_values(*epoch_local_committed),
        None => store.values(),
    }
}

/// Some execution of `task` from a fresh view made the reads and writes of `trace` and returned `result`.
#[verifier::prophetic]
pub open spec fn invoked_as<S: OptimisticCommitStore, T, R>(
    task: T,
    trace: TracedTask<S::Value>,
    result: R,
) -> bool where T: Task<S::Value, Output = R> {
    exists|view: &mut ReadView<S>, out: (R, Vec<(ObjId, S::Value)>)|
        {
            &&& #[trigger] call_ensures(T::run::<ReadView<S>>, (&task, view), out)
            &&& view.read_seq().len() == 0
            &&& trace.reads == final(view).read_seq().map_values(
                |o: ObjId| (o, view.state().get(o)),
            )
            &&& trace.writes == out.1@
            &&& out.0 == result
        }
}

/// No execution of `task` panics, including its storage reads through `ReadView::get`.
/// Task termination is a separate liveness assumption.
/// Verified view code can still panic; Verus never proves this no-panic assumption for a successful epoch.
pub uninterp spec fn no_panic<T>(task: T) -> bool;

} // verus!
