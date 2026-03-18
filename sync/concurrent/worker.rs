// Copyright (c) Mysten Labs, Inc.
// SPDX-License-Identifier: Apache-2.0
//! Concurrent worker lifecycle using per-object commit fragments.
use super::runtime::TrustedConcurrentNotifyAdapter;
use crate::framework::concurrent_boundary::{
    commit_effects_concurrent, write_frags_match_invariants,
};
use crate::framework::concurrent_ghost::{ObjInvariant, WriteFragList};
use crate::framework::types::*;
use std::vec::Vec;
use vstd::prelude::*;
use vstd::seq::Seq;
use vstd::set::Set;

verus! {

#[verifier::external_body]
fn invoke_worker_body<F: FnOnce()>(body: F) {
    body()
}

/// Pure object-set view of an exec write set.
pub open spec fn write_set_objs(write_set: Seq<(ObjId, SeqNum)>) -> Set<ObjId> {
    Set::new(|obj: ObjId| exists|i: int| 0 <= i < write_set.len() && write_set[i].0 == obj)
}

/// One fragment per written object requires object uniqueness in the write set.
pub open spec fn unique_write_set_objs(write_set: Seq<(ObjId, SeqNum)>) -> bool {
    forall|i: int, j: int| 0 <= i < j < write_set.len() ==> write_set[i].0 != write_set[j].0
}

/// Concurrent worker lifecycle: wait, run body, commit fragments, signal.
pub fn concurrent_worker_lifecycle<F: FnOnce()>(
    runtime: &TrustedConcurrentNotifyAdapter,
    write_set: &Vec<(ObjId, SeqNum)>,
    tracked invariants: Seq<ObjInvariant>,
    frags: WriteFragList,
    body: F,
) -> (result: WriteFragList)
    requires
        unique_write_set_objs(write_set@),
        frags.wf(),
        frags.no_overflow(),
        frags.objs() == write_set_objs(write_set@),
        write_frags_match_invariants(invariants, frags),
    ensures
        result.wf(),
        result.objs() == frags.objs(),
        forall|obj: ObjId|
            frags.objs().contains(obj) ==> result.versions().contains_key(obj)
                && result.versions()[obj] == frags.versions()[obj].next_spec(),
{
    runtime.wait_for_deps(write_set);
    invoke_worker_body(body);
    let advanced = commit_effects_concurrent(Tracked(invariants), frags);
    runtime.signal_successors(write_set);
    runtime.finalize_committed_frags(write_set, advanced)
}

} // verus!
