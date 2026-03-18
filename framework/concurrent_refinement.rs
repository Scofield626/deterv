// Copyright (c) Mysten Labs, Inc.
// SPDX-License-Identifier: Apache-2.0
//! Refinement facts for the concurrent fragment-based commit path.
use super::boundary::{advance_head, head_version};
use super::concurrent_ghost::{lemma_write_frag_versions_domain_matches_objs, WriteFragList};
use super::types::*;
use vstd::map::Map;
use vstd::prelude::*;

verus! {

/// The per-object map after advancing every fragment once.
pub open spec fn advance_write_frag_versions(frags: WriteFragList) -> Map<ObjId, SeqNum> {
    Map::new(
        |obj: ObjId| frags.objs().contains(obj),
        |obj: ObjId| frags.versions()[obj].next_spec(),
    )
}

/// Advancing each fragment independently matches `advance_head`.
pub proof fn lemma_advance_write_frags_refines_head(frags: WriteFragList)
    requires
        frags.wf(),
        frags.no_overflow(),
    ensures
        advance_write_frag_versions(frags) == advance_head(frags.versions(), frags.objs()),
{
    lemma_write_frag_versions_domain_matches_objs(frags.view());

    assert forall|obj: ObjId| #[trigger]
        advance_write_frag_versions(frags).contains_key(obj) == #[trigger] advance_head(
            frags.versions(),
            frags.objs(),
        ).contains_key(obj) by {
        assert(advance_write_frag_versions(frags).contains_key(obj) == frags.objs().contains(obj));
        assert(advance_head(frags.versions(), frags.objs()).contains_key(obj) == (
        frags.versions().contains_key(obj) || frags.objs().contains(obj)));
        assert(frags.versions().contains_key(obj) == frags.objs().contains(obj));
    }

    assert forall|obj: ObjId|
        advance_write_frag_versions(frags).contains_key(obj) implies advance_write_frag_versions(
        frags,
    )[obj] == advance_head(frags.versions(), frags.objs())[obj] by {
        assert(frags.objs().contains(obj));
        assert(frags.versions().contains_key(obj));
        assert(head_version(frags.versions(), obj) == frags.versions()[obj]);
    }

    assert(advance_write_frag_versions(frags) =~= advance_head(frags.versions(), frags.objs()));
}

} // verus!
