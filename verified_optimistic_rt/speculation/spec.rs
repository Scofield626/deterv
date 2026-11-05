//! The callback contract, the no-panic assumption, and the read-set and view definitions they use.
use super::ReadView;
use crate::framework::spec::history::Txn;
use crate::framework::spec::task::{reads_determine_output, TaskSemantics};
use crate::framework::store::{Optimistic, OptimisticCommitStore, StoreHandle};
use crate::framework::types::ObjId;
use vstd::prelude::*;

verus! {

/// Objects named by a read sequence.
pub open spec fn read_set(reads: Seq<ObjId>) -> ISet<ObjId> {
    ISet::new(|obj: ObjId| exists|i: int| 0 <= i < reads.len() && #[trigger] reads[i] == obj)
}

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

/// Callback contract: from a fresh view, the callback returns `semantics` of the view's values.
/// Its read set must cover every object that output depends on, including branch-dependent reads.
/// Verus checks it for verified callbacks; otherwise it is the deterministic-task assumption.
#[verifier::prophetic]
pub open spec fn deterministic_optimistic_task<S: OptimisticCommitStore, F, R>(
    task: F,
    semantics: TaskSemantics<S::Value, R>,
) -> bool where F: Fn(&mut ReadView<S>) -> (R, Vec<(ObjId, S::Value)>) {
    forall|view: &mut ReadView<S>, out: (R, Vec<(ObjId, S::Value)>)| #[trigger]
        task.ensures((view,), out) && view.reads().len() == 0 ==> {
            &&& semantics(view.values()).result == out.0
            &&& semantics(view.values()).writes == out.1@
            &&& reads_determine_output(semantics, view.values(), read_set(final(view).reads()))
        }
}

/// An invocation as a transaction: each read paired with the value in `values`, then `writes`.
pub open spec fn observed_txn<V>(
    reads: Seq<ObjId>,
    values: IMap<ObjId, V>,
    writes: Seq<(ObjId, V)>,
) -> Txn<V> {
    Txn { reads: reads.map_values(|object: ObjId| (object, values.get(object))), writes }
}

/// Some call of `task` from a fresh view made the reads and writes of `txn` and returned `result`.
#[verifier::prophetic]
pub open spec fn invoked_as<S: OptimisticCommitStore, F, R>(
    task: F,
    txn: Txn<S::Value>,
    result: R,
) -> bool where F: Fn(&mut ReadView<S>) -> (R, Vec<(ObjId, S::Value)>) {
    exists|view: &mut ReadView<S>, out: (R, Vec<(ObjId, S::Value)>)|
        {
            &&& #[trigger] task.ensures((view,), out)
            &&& view.reads().len() == 0
            &&& txn == observed_txn(final(view).reads(), view.values(), out.1@)
            &&& out.0 == result
        }
}

/// No call of `task` panics, including its storage reads through `ReadView::get`.
/// Callback termination is a separate liveness assumption.
/// Verified view code can still panic; Verus never proves this no-panic assumption for a successful epoch.
pub uninterp spec fn does_not_panic<F>(task: F) -> bool;

} // verus!
