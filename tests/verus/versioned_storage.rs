#![verifier::deprecated_postcondition_mut_ref_style(true)]
//! Storage callers must exclude version overflow.
#[path = "../../framework/mod.rs"]
pub mod framework;
use framework::spec::versions::head_version;
use framework::store::{StoreHandle, Versioned, VersionedCommitStore};
use framework::types::*;
use vstd::prelude::*;

verus! {

fn write_advance_one<S: VersionedCommitStore>(
    store: &mut StoreHandle<S, Versioned>,
    object: ObjId,
    value: S::Value,
)
    requires
        cfg!(reject_storage_overflow) || head_version(old(store).versions(), object).can_advance(),
{
    store.write_advance(0, object, value);
}

} // verus!
