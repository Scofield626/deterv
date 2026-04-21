// Copyright (c) Mysten Labs, Inc.
// SPDX-License-Identifier: Apache-2.0
//! Core version-advancement specs and commutativity.
//!
//! `advance_head` is the single spec that describes what a commit does to
//! per-object versions.  `lemma_advance_head_commutes` proves disjoint
//! write sets commute — the foundation of schedule independence.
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

/// Advance head by +1 for every object in `writes`.
/// Written objects are added to the domain if not already present (new objects
/// start at INITIAL_VERSION and advance to INITIAL_VERSION+1).
/// Objects not in `writes` keep their current version.
pub open spec fn advance_head(head: Map<ObjId, SeqNum>, writes: Set<ObjId>) -> Map<ObjId, SeqNum> {
    Map::new(
        |obj: ObjId| head.contains_key(obj) || writes.contains(obj),
        |obj: ObjId|
            if writes.contains(obj) {
                head_version(head, obj).next_spec()
            } else {
                head[obj]
            },
    )
}

// =========================================================================
// Commutativity helpers
// =========================================================================
proof fn lemma_advance_head_writes_value(head: Map<ObjId, SeqNum>, writes: Set<ObjId>, obj: ObjId)
    requires
        writes.contains(obj),
        head_version(head, obj).value < MAX_VERSION,
    ensures
        advance_head(head, writes).contains_key(obj),
        advance_head(head, writes)[obj] == head_version(head, obj).next_spec(),
{
    let advanced = advance_head(head, writes);
    assert(advanced.contains_key(obj));
    assert(advanced[obj] == head_version(head, obj).next_spec());
}

proof fn lemma_head_version_preserved_by_disjoint_advance(
    head: Map<ObjId, SeqNum>,
    writes: Set<ObjId>,
    obj: ObjId,
)
    requires
        !writes.contains(obj),
        forall|o: ObjId|
            #![auto]
            writes.contains(o) && head.contains_key(o) ==> head[o].value < MAX_VERSION,
    ensures
        head_version(advance_head(head, writes), obj) == head_version(head, obj),
{
    let advanced = advance_head(head, writes);
    if head.contains_key(obj) {
        assert(advanced.contains_key(obj));
        assert(advanced[obj] == head[obj]);
        assert(head_version(advanced, obj) == advanced[obj]);
        assert(head_version(head, obj) == head[obj]);
    } else {
        assert(!advanced.contains_key(obj));
        assert(head_version(advanced, obj).value == INITIAL_VERSION);
        assert(head_version(head, obj).value == INITIAL_VERSION);
    }
}

// =========================================================================
// Schedule independence
// =========================================================================
/// One direction of the commutativity proof: for a single `obj` known to be in
/// `writes_first` and disjoint from `writes_second`, show that
/// `(first ∘ second)[obj] == (second ∘ first)[obj]`.
///
/// Called twice by `lemma_advance_head_commutes` — once with roles of A/B
/// swapped — covering both "obj in writes_a" and "obj in writes_b" branches.
proof fn lemma_one_sided_commute(
    head: Map<ObjId, SeqNum>,
    writes_first: Set<ObjId>,
    writes_second: Set<ObjId>,
    obj: ObjId,
)
    requires
        writes_first.disjoint(writes_second),
        writes_first.contains(obj),
        forall|o: ObjId|
            #![auto]
            writes_first.contains(o) && head.contains_key(o) ==> head[o].value < MAX_VERSION,
        forall|o: ObjId|
            #![auto]
            writes_second.contains(o) && head.contains_key(o) ==> head[o].value < MAX_VERSION,
    ensures
        advance_head(advance_head(head, writes_first), writes_second)[obj] == advance_head(
            advance_head(head, writes_second),
            writes_first,
        )[obj],
{
    let h_first = advance_head(head, writes_first);
    let h_second = advance_head(head, writes_second);
    let first_then_second = advance_head(h_first, writes_second);
    let second_then_first = advance_head(h_second, writes_first);

    assert(!writes_second.contains(obj));
    assert(head_version(head, obj).value < MAX_VERSION) by {
        if head.contains_key(obj) {
            assert(head_version(head, obj) == head[obj]);
            assert(head[obj].value < MAX_VERSION);
        } else {
            assert(head_version(head, obj).value == INITIAL_VERSION);
        }
    }
    lemma_advance_head_writes_value(head, writes_first, obj);
    lemma_head_version_preserved_by_disjoint_advance(head, writes_second, obj);
    assert(head_version(h_second, obj).value < MAX_VERSION);
    lemma_advance_head_writes_value(h_second, writes_first, obj);
    assert(first_then_second[obj] == h_first[obj]);
    assert(second_then_first[obj] == head_version(h_second, obj).next_spec());
}

/// `advance_head` commutes for disjoint write sets.
///
/// If tasks A and B touch non-overlapping objects, applying them in either
/// order produces the same head state.  This is the key lemma for
/// schedule-independence: two independent tasks can execute in any order
/// and still arrive at the same ghost state.
///
/// Used to justify `valid_execution_trace`'s fixed-order log: any permutation
/// of mutually-independent transactions is equivalent to the canonical order.
pub proof fn lemma_advance_head_commutes(
    head: Map<ObjId, SeqNum>,
    writes_a: Set<ObjId>,
    writes_b: Set<ObjId>,
)
    requires
        writes_a.disjoint(writes_b),
        forall|obj: ObjId|
            #![auto]
            writes_a.contains(obj) && head.contains_key(obj) ==> head[obj].value < MAX_VERSION,
        forall|obj: ObjId|
            #![auto]
            writes_b.contains(obj) && head.contains_key(obj) ==> head[obj].value < MAX_VERSION,
    ensures
        advance_head(advance_head(head, writes_a), writes_b) == advance_head(
            advance_head(head, writes_b),
            writes_a,
        ),
{
    let h_a = advance_head(head, writes_a);
    let h_b = advance_head(head, writes_b);
    let ab = advance_head(h_a, writes_b);
    let ba = advance_head(h_b, writes_a);

    assert(ab =~= ba) by {
        // Domain equality: both equal head.contains_key(obj) || writes_a.contains(obj) || writes_b.contains(obj)
        assert forall|obj: ObjId| ab.contains_key(obj) == ba.contains_key(obj) by {}

        // Value equality: case-split on which write set (if any) contains obj
        assert forall|obj: ObjId| ab.contains_key(obj) implies #[trigger] ab[obj] == ba[obj] by {
            if writes_a.contains(obj) {
                lemma_one_sided_commute(head, writes_a, writes_b, obj);
            } else if writes_b.contains(obj) {
                lemma_one_sided_commute(head, writes_b, writes_a, obj);
            } else {
                assert(head.contains_key(obj));
                assert(h_a[obj] == head[obj]);
                assert(h_b[obj] == head[obj]);
                assert(ab[obj] == h_a[obj]);
                assert(ba[obj] == h_b[obj]);
            }
        }
    }
}

} // verus!
