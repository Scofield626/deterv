//! Core version-advancement specs.
//!
//! `advance_head` is the single spec that describes what a commit does to
//! per-object versions.
#![cfg_attr(verus_keep_ghost, verus::trusted)]
use crate::framework::types::*;
use vstd::imap::IMap;
use vstd::iset::ISet;
use vstd::prelude::*;

verus! {

/// Current version of an object: existing value or INITIAL_VERSION for new objects.
pub open spec fn head_version(head: IMap<ObjId, SeqNum>, obj: ObjId) -> SeqNum {
    if head.contains_key(obj) {
        head[obj]
    } else {
        SeqNum { value: INITIAL_VERSION }
    }
}

/// Advance head by +1 for every object in `accesses`.
/// Accessed objects are added to the domain if not already present (new objects
/// start at INITIAL_VERSION and advance to INITIAL_VERSION+1).
/// Objects not in `accesses` keep their current version.
pub open spec fn advance_head(head: IMap<ObjId, SeqNum>, accesses: ISet<ObjId>) -> IMap<
    ObjId,
    SeqNum,
> {
    IMap::new(
        |obj: ObjId| head.contains_key(obj) || accesses.contains(obj),
        |obj: ObjId|
            if accesses.contains(obj) {
                head_version(head, obj).next_spec()
            } else {
                head[obj]
            },
    )
}

} // verus!
