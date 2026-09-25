// Copyright (c) Mysten Labs, Inc.
// SPDX-License-Identifier: Apache-2.0
//! Core version-advancement specs.
//!
//! `advance_head` is the single spec that describes what a commit does to
//! per-object versions.
use super::types::*;
use vstd::map::Map;
use vstd::prelude::*;
use vstd::set::Set;

verus! {

/// Current version of an object: existing value or INITIAL_VERSION for new objects.
pub open spec fn head_version(head: Map<ObjId, SeqNum>, obj: ObjId) -> SeqNum {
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
pub open spec fn advance_head(head: Map<ObjId, SeqNum>, accesses: Set<ObjId>) -> Map<
    ObjId,
    SeqNum,
> {
    Map::new(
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
