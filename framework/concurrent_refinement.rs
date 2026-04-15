// Copyright (c) Mysten Labs, Inc.
// SPDX-License-Identifier: Apache-2.0
//! Refinement facts for the concurrent write permit-based commit path.
use super::boundary::{advance_head, head_version};
use super::concurrent_ghost::{lemma_write_permit_versions_domain_matches_objs, WritePermitList};
use super::types::*;
use vstd::map::Map;
use vstd::prelude::*;

verus! {

/// The per-object map after advancing every write permit once.
pub open spec fn advance_write_permit_versions(permits: WritePermitList) -> Map<ObjId, SeqNum> {
    Map::new(
        |obj: ObjId| permits.objs().contains(obj),
        |obj: ObjId| permits.versions()[obj].next_spec(),
    )
}

/// Advancing each write permit independently matches `advance_head`.
pub proof fn lemma_advance_write_permits_refines_head(permits: WritePermitList)
    requires
        permits.wf(),
        permits.no_overflow(),
    ensures
        advance_write_permit_versions(permits) == advance_head(permits.versions(), permits.objs()),
{
    lemma_write_permit_versions_domain_matches_objs(permits.view());

    assert forall|obj: ObjId| #[trigger]
        advance_write_permit_versions(permits).contains_key(obj) == #[trigger] advance_head(
            permits.versions(),
            permits.objs(),
        ).contains_key(obj) by {
        assert(advance_write_permit_versions(permits).contains_key(obj) == permits.objs().contains(
            obj,
        ));
        assert(advance_head(permits.versions(), permits.objs()).contains_key(obj) == (
        permits.versions().contains_key(obj) || permits.objs().contains(obj)));
        assert(permits.versions().contains_key(obj) == permits.objs().contains(obj));
    }

    assert forall|obj: ObjId|
        #![auto]
        advance_write_permit_versions(permits).contains_key(
            obj,
        ) implies advance_write_permit_versions(permits)[obj] == advance_head(
        permits.versions(),
        permits.objs(),
    )[obj] by {
        assert(permits.objs().contains(obj));
        assert(permits.versions().contains_key(obj));
        assert(head_version(permits.versions(), obj) == permits.versions()[obj]);
    }

    assert(advance_write_permit_versions(permits) =~= advance_head(
        permits.versions(),
        permits.objs(),
    ));
}

} // verus!
