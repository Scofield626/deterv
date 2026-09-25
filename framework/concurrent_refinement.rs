// Copyright (c) Mysten Labs, Inc.
// SPDX-License-Identifier: Apache-2.0
//! Refinement facts for the concurrent access permit-based commit path.
use super::boundary::{advance_head, head_version};
use super::concurrent_ghost::{lemma_access_permit_versions_domain_matches_objs, AccessPermitList};
use super::types::*;
use vstd::map::Map;
use vstd::prelude::*;

verus! {

/// The per-object map after advancing every access permit once.
pub open spec fn advance_access_permit_versions(permits: AccessPermitList) -> Map<ObjId, SeqNum> {
    Map::new(
        |obj: ObjId| permits.objs().contains(obj),
        |obj: ObjId| permits.versions()[obj].next_spec(),
    )
}

/// Advancing each access permit independently matches `advance_head`.
pub proof fn lemma_advance_access_permits_refines_head(permits: AccessPermitList)
    requires
        permits.wf(),
        permits.no_overflow(),
    ensures
        advance_access_permit_versions(permits) == advance_head(permits.versions(), permits.objs()),
{
    lemma_access_permit_versions_domain_matches_objs(permits.view());

    assert forall|obj: ObjId| #[trigger]
        advance_access_permit_versions(permits).contains_key(obj) == #[trigger] advance_head(
            permits.versions(),
            permits.objs(),
        ).contains_key(obj) by {
        assert(advance_access_permit_versions(permits).contains_key(obj) == permits.objs().contains(
            obj,
        ));
        assert(advance_head(permits.versions(), permits.objs()).contains_key(obj) == (
        permits.versions().contains_key(obj) || permits.objs().contains(obj)));
        assert(permits.versions().contains_key(obj) == permits.objs().contains(obj));
    }

    assert forall|obj: ObjId|
        #![auto]
        advance_access_permit_versions(permits).contains_key(
            obj,
        ) implies advance_access_permit_versions(permits)[obj] == advance_head(
        permits.versions(),
        permits.objs(),
    )[obj] by {
        assert(permits.objs().contains(obj));
        assert(permits.versions().contains_key(obj));
        assert(head_version(permits.versions(), obj) == permits.versions()[obj]);
    }

    assert(advance_access_permit_versions(permits) =~= advance_head(
        permits.versions(),
        permits.objs(),
    ));
}

/// One task's commit batch realizes exactly one `advance_head` step.
///
/// `before`/`after` are the input and output `AccessPermitList`s of one
/// `commit_effects_concurrent_ghost` call; the `requires` are that call's
/// postcondition (object set preserved, every object's version advanced by one).
/// The conclusion is that the post-batch version map equals
/// `advance_head(before.versions(), before.objs())` — so a task's batch of
/// per-object `commit_one`s coincides with the single version-map step the
/// sequential model takes per transaction.
pub proof fn lemma_commit_batch_refines_advance_head(
    before: AccessPermitList,
    after: AccessPermitList,
)
    requires
        before.wf(),
        before.no_overflow(),
        after.objs() == before.objs(),
        forall|obj: ObjId|
            #![auto]
            before.objs().contains(obj) ==> after.versions().contains_key(obj)
                && after.versions()[obj] == before.versions()[obj].next_spec(),
    ensures
        after.versions() == advance_head(before.versions(), before.objs()),
{
    // advancing each permit once equals one advance_head on the version map.
    lemma_advance_access_permits_refines_head(before);
    // Domain agreement: a permit list's version map has the same keys as its obj set.
    lemma_access_permit_versions_domain_matches_objs(after.view());
    lemma_access_permit_versions_domain_matches_objs(before.view());

    assert(after.versions() =~= advance_access_permit_versions(before)) by {
        assert forall|obj: ObjId|
            #![auto]
            after.versions().contains_key(obj) == advance_access_permit_versions(
                before,
            ).contains_key(obj) by {
            // after.versions().contains_key(obj) == after.objs().contains(obj)
            //                                    == before.objs().contains(obj)
            // advance_access_permit_versions(before).contains_key(obj) == before.objs().contains(obj)
        }
        assert forall|obj: ObjId|
            #![auto]
            after.versions().contains_key(obj) implies after.versions()[obj]
            == advance_access_permit_versions(before)[obj] by {
            assert(after.objs().contains(obj));
            assert(before.objs().contains(obj));
            // after.versions()[obj] == before.versions()[obj].next_spec()  (from requires)
            // advance_access_permit_versions(before)[obj] == before.versions()[obj].next_spec()
        }
    }
}

} // verus!
