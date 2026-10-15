#![verifier::deprecated_postcondition_mut_ref_style(true)]
//! Storage callers must supply distinct accesses, cover writes, and exclude overflow.
#[path = "../../framework/mod.rs"]
pub mod framework;
use framework::spec::versions::head_version;
use framework::types::*;
use framework::versioned_store::VersionedCommitStore;
use vstd::prelude::*;

verus! {

broadcast use {vstd::seq::group_seq_lemmas, vstd::seq_lib::group_seq_properties};

fn commit_one<S: VersionedCommitStore>(store: &mut S, object: ObjId, value: S::Value)
    requires
        cfg!(reject_storage_overflow) || head_version(old(store).versions(), object).value
            < MAX_VERSION,
{
    let mut writes = Vec::new();
    writes.push((object, value));
    let mut access = Vec::new();
    #[cfg(not(reject_missing_write_access))]
    access.push(object);
    #[cfg(reject_duplicate_access)]
    access.push(object);
    #[cfg(not(reject_missing_write_access))]
    assert(access@.to_set().to_iset() =~= iset![object]);
    store.commit_versioned(0, &writes, &access);
}

fn ordered_writes<S: VersionedCommitStore>(
    store: &mut S,
    object: ObjId,
    first: S::Value,
    last: S::Value,
)
    requires
        head_version(old(store).versions(), object).value < MAX_VERSION,
    ensures
        store.values() == old(store).values().insert(object, last),
{
    let mut writes = Vec::new();
    writes.push((object, first));
    writes.push((object, last));
    let mut access = Vec::new();
    access.push(object);
    assert(access@.to_set().to_iset() =~= iset![object]);
    store.commit_versioned(0, &writes, &access);
    reveal_with_fuel(framework::versioned_store::apply_writes, 3);
}

} // verus!
