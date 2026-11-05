//! The no-panic assumption and the view definition.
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

/// No execution of `task` panics, including its storage reads through `ReadView::get`.
/// Task termination is a separate liveness assumption.
/// Verified view code can still panic; Verus never proves this no-panic assumption for a successful epoch.
pub uninterp spec fn does_not_panic<T>(task: T) -> bool;

} // verus!
