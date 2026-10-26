//! Storage callers must exclude version overflow.
#![verifier::deprecated_postcondition_mut_ref_style(true)]
#[path = "../../framework/mod.rs"]
pub mod framework;
use framework::spec::versions::head_version;
use framework::store::{Optimistic, OptimisticCommitStore, StoreHandle};
use framework::types::*;
use vstd::prelude::*;

verus! {

fn write_advance_one<S: OptimisticCommitStore>(
    store: &mut StoreHandle<S, Optimistic>,
    object: ObjId,
    value: S::Value,
)
    requires
        cfg!(reject_storage_overflow) || head_version(old(store).versions(), object).can_advance(),
{
    store.write_advance(0, object, value);
}

} // verus!
