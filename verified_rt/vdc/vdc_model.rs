// Copyright (c) Mysten Labs, Inc.
// SPDX-License-Identifier: Apache-2.0
use crate::framework::types::*;
use vstd::map::Map;
use vstd::prelude::*;
use vstd::seq::Seq;
use vstd::set::Set;

verus! {

/// No two entries in `obj_versions` share the same `ObjId`.
pub open spec fn unique_obj_ids(obj_versions: Seq<(ObjId, SeqNum)>) -> bool {
    forall|i: int, j: int|
        0 <= i < j < obj_versions.len() ==> obj_versions[i].0 != obj_versions[j].0
}

/// The set of objects mentioned by one verified-runtime `obj_versions` list.
///
/// This intentionally collapses duplicate `(obj, seq)` entries to a pure object
/// set, matching the write-set view used by the ghost `register_task` model.
pub open spec fn obj_versions_write_set(obj_versions: Seq<(ObjId, SeqNum)>) -> Set<ObjId> {
    Set::new(|obj: ObjId| exists|i: int| 0 <= i < obj_versions.len() && obj_versions[i].0 == obj)
}

/// The sequence number associated with `obj` in `obj_versions`.
///
/// With the `unique_obj_ids` precondition on the API, each object appears
/// at most once, so "first occurrence" is the only occurrence.
pub open spec fn first_seq_for_obj(obj_versions: Seq<(ObjId, SeqNum)>, obj: ObjId) -> SeqNum
    recommends
        obj_versions_write_set(obj_versions).contains(obj),
{
    let i = choose|i: int|
        0 <= i < obj_versions.len() && obj_versions[i].0 == obj && forall|j: int|
            0 <= j < i ==> obj_versions[j].0 != obj;
    obj_versions[i].1
}

/// The defaulting registered-version view used by `SyncVdc`.
pub open spec fn registered_version_from_view(
    registered: Map<ObjId, SeqNum>,
    obj: ObjId,
) -> SeqNum {
    if registered.contains_key(obj) {
        registered[obj]
    } else {
        SeqNum { value: INITIAL_VERSION }
    }
}

/// Runtime version-consistency phrased directly over a `SyncVdc` registered view.
pub open spec fn obj_versions_match_registered_view(
    registered: Map<ObjId, SeqNum>,
    obj_versions: Seq<(ObjId, SeqNum)>,
) -> bool {
    forall|obj: ObjId|
        obj_versions_write_set(obj_versions).contains(obj) ==> first_occurrence_map(
            obj_versions,
        )[obj] == registered_version_from_view(registered, obj)
}

/// Ghost post-state of the registered view after one verified-runtime registration.
pub open spec fn registered_view_after_sync_rt_registration(
    old_registered: Map<ObjId, SeqNum>,
    new_registered: Map<ObjId, SeqNum>,
    obj_versions: Seq<(ObjId, SeqNum)>,
) -> bool
    recommends
        forall|obj: ObjId|
            obj_versions_write_set(obj_versions).contains(obj) ==> registered_version_from_view(
                old_registered,
                obj,
            ).value < u64::MAX,
{
    &&& forall|obj: ObjId|
        obj_versions_write_set(obj_versions).contains(obj) ==> new_registered.contains_key(obj)
            && new_registered[obj] == registered_version_from_view(old_registered, obj).next_spec()
    &&& forall|obj: ObjId|
        !obj_versions_write_set(obj_versions).contains(obj) && old_registered.contains_key(obj)
            ==> new_registered.contains_key(obj) && new_registered[obj] == old_registered[obj]
}

/// The per-object first-occurrence map induced by verified-runtime dedup.
pub open spec fn first_occurrence_map(obj_versions: Seq<(ObjId, SeqNum)>) -> Map<ObjId, SeqNum> {
    Map::new(
        |obj: ObjId| obj_versions_write_set(obj_versions).contains(obj),
        |obj: ObjId| first_seq_for_obj(obj_versions, obj),
    )
}

/// The concrete prior-slot sequence contains exactly the non-initial
/// `(obj, seq)` entries from `obj_versions`.
pub open spec fn prior_slot_seq(obj_versions: Seq<(ObjId, SeqNum)>) -> Seq<(ObjId, SeqNum)>
    decreases obj_versions.len(),
{
    if obj_versions.len() == 0 {
        Seq::empty()
    } else {
        let prefix = obj_versions.take(obj_versions.len() - 1);
        let last = obj_versions[obj_versions.len() - 1];
        if last.1.value > INITIAL_VERSION {
            prior_slot_seq(prefix).push(last)
        } else {
            prior_slot_seq(prefix)
        }
    }
}

/// The concrete successor-slot sequence for `obj_versions`.
pub open spec fn next_slot_seq(obj_versions: Seq<(ObjId, SeqNum)>) -> Seq<(ObjId, SeqNum)>
    decreases obj_versions.len(),
{
    if obj_versions.len() == 0 {
        Seq::empty()
    } else {
        let prefix = obj_versions.take(obj_versions.len() - 1);
        let last = obj_versions[obj_versions.len() - 1];
        next_slot_seq(prefix).push((last.0, last.1.next_spec()))
    }
}

pub open spec fn prior_slots_match_obj_versions(
    prior_slots: Seq<(ObjId, SeqNum)>,
    obj_versions: Seq<(ObjId, SeqNum)>,
) -> bool {
    &&& forall|i: int|
        0 <= i < prior_slots.len() ==> exists|j: int|
            0 <= j < obj_versions.len() && #[trigger] prior_slots[i] == obj_versions[j]
                && prior_slots[i].1.value > INITIAL_VERSION
    &&& forall|j: int|
        0 <= j < obj_versions.len() && #[trigger] obj_versions[j].1.value > INITIAL_VERSION
            ==> exists|i: int|
            0 <= i < prior_slots.len() && #[trigger] prior_slots[i] == obj_versions[j]
}

/// The concrete next-slot sequence contains exactly the successor slot for
/// each `(obj, seq)` entry in `obj_versions`.
pub open spec fn next_slots_match_obj_versions(
    next_slots: Seq<(ObjId, SeqNum)>,
    obj_versions: Seq<(ObjId, SeqNum)>,
) -> bool {
    &&& next_slots.len() == obj_versions.len()
    &&& forall|i: int|
        0 <= i < obj_versions.len() ==> next_slots[i] == (
            obj_versions[i].0,
            obj_versions[i].1.next_spec(),
        )
}

pub proof fn lemma_prior_slot_seq_push(prefix: Seq<(ObjId, SeqNum)>, slot: (ObjId, SeqNum))
    ensures
        prior_slot_seq(prefix.push(slot)) == if slot.1.value > INITIAL_VERSION {
            prior_slot_seq(prefix).push(slot)
        } else {
            prior_slot_seq(prefix)
        },
{
    let extended = prefix.push(slot);
    assert(extended.len() > 0);
    assert(extended.take(extended.len() - 1) =~= prefix);
    assert(extended[extended.len() - 1] == slot);
}

pub proof fn lemma_next_slot_seq_push(prefix: Seq<(ObjId, SeqNum)>, slot: (ObjId, SeqNum))
    requires
        slot.1.value < u64::MAX,
    ensures
        next_slot_seq(prefix.push(slot)) == next_slot_seq(prefix).push(
            (slot.0, slot.1.next_spec()),
        ),
{
    let extended = prefix.push(slot);
    assert(extended.len() > 0);
    assert(extended.take(extended.len() - 1) =~= prefix);
    assert(extended[extended.len() - 1] == slot);
}

pub proof fn lemma_next_slot_seq_indexes(obj_versions: Seq<(ObjId, SeqNum)>)
    requires
        forall|i: int| 0 <= i < obj_versions.len() ==> obj_versions[i].1.value < u64::MAX,
    ensures
        next_slot_seq(obj_versions).len() == obj_versions.len(),
        forall|i: int|
            0 <= i < obj_versions.len() ==> next_slot_seq(obj_versions)[i] == (
                obj_versions[i].0,
                obj_versions[i].1.next_spec(),
            ),
    decreases obj_versions.len(),
{
    if obj_versions.len() == 0 {
    } else {
        let prefix = obj_versions.take(obj_versions.len() - 1);
        let last = obj_versions[obj_versions.len() - 1];
        lemma_next_slot_seq_indexes(prefix);
        lemma_next_slot_seq_push(prefix, last);
        assert(obj_versions =~= prefix.push(last));
        assert(next_slot_seq(obj_versions) == next_slot_seq(prefix).push(
            (last.0, last.1.next_spec()),
        ));
        assert(next_slot_seq(obj_versions).len() == next_slot_seq(prefix).len() + 1);
        assert(next_slot_seq(prefix).len() == prefix.len());
        assert(prefix.len() + 1 == obj_versions.len());
        assert forall|i: int| 0 <= i < obj_versions.len() implies next_slot_seq(obj_versions)[i]
            == (obj_versions[i].0, obj_versions[i].1.next_spec()) by {
            if i == obj_versions.len() - 1 {
                assert(obj_versions[i] == last);
                assert(next_slot_seq(obj_versions)[i] == (last.0, last.1.next_spec()));
            } else {
                assert(0 <= i < prefix.len());
                assert(obj_versions[i] == prefix[i]);
                assert(next_slot_seq(obj_versions)[i] == next_slot_seq(prefix)[i]);
            }
        }
    }
}

pub proof fn lemma_prior_slot_seq_matches_obj_versions(obj_versions: Seq<(ObjId, SeqNum)>)
    requires
        unique_obj_ids(obj_versions),
    ensures
        prior_slots_match_obj_versions(prior_slot_seq(obj_versions), obj_versions),
    decreases obj_versions.len(),
{
    if obj_versions.len() == 0 {
    } else {
        let prefix = obj_versions.take(obj_versions.len() - 1);
        let last = obj_versions[obj_versions.len() - 1];
        lemma_prior_slot_seq_matches_obj_versions(prefix);
        lemma_prior_slot_seq_push(prefix, last);
        assert(obj_versions =~= prefix.push(last));

        assert forall|i: int|
            #![trigger prior_slot_seq(obj_versions)[i]]
            0 <= i < prior_slot_seq(obj_versions).len() implies exists|j: int|
            0 <= j < obj_versions.len() && prior_slot_seq(obj_versions)[i] == obj_versions[j]
                && prior_slot_seq(obj_versions)[i].1.value > INITIAL_VERSION by {
            if last.1.value > INITIAL_VERSION && i == prior_slot_seq(prefix).len() {
                assert(prior_slot_seq(obj_versions)[i] == last);
                assert(obj_versions[obj_versions.len() - 1] == last);
            } else {
                assert(i < prior_slot_seq(prefix).len());
                let j = choose|j: int|
                    0 <= j < prefix.len() && prior_slot_seq(prefix)[i] == prefix[j]
                        && prior_slot_seq(prefix)[i].1.value > INITIAL_VERSION;
                assert(j < obj_versions.len());
                assert(prefix[j] == obj_versions[j]);
                assert(prior_slot_seq(obj_versions)[i] == prior_slot_seq(prefix)[i]);
            }
        }

        assert forall|j: int|
            #![trigger obj_versions[j]]
            0 <= j < obj_versions.len() && obj_versions[j].1.value > INITIAL_VERSION implies exists|
            i: int,
        |
            0 <= i < prior_slot_seq(obj_versions).len() && prior_slot_seq(obj_versions)[i]
                == obj_versions[j] by {
            if j == obj_versions.len() - 1 {
                assert(last.1.value > INITIAL_VERSION);
                let i = prior_slot_seq(prefix).len() as int;
                assert(i < prior_slot_seq(obj_versions).len());
                assert(prior_slot_seq(obj_versions)[i] == last);
                assert(obj_versions[j] == last);
            } else {
                let i = choose|i: int|
                    0 <= i < prior_slot_seq(prefix).len() && prior_slot_seq(prefix)[i] == prefix[j];
                assert(i < prior_slot_seq(obj_versions).len());
                assert(prefix[j] == obj_versions[j]);
                assert(prior_slot_seq(obj_versions)[i] == prior_slot_seq(prefix)[i]);
            }
        }
    }
}

pub proof fn lemma_next_slot_seq_matches_obj_versions(obj_versions: Seq<(ObjId, SeqNum)>)
    requires
        forall|i: int| 0 <= i < obj_versions.len() ==> obj_versions[i].1.value < u64::MAX,
    ensures
        next_slots_match_obj_versions(next_slot_seq(obj_versions), obj_versions),
{
    lemma_next_slot_seq_indexes(obj_versions);
}

} // verus!
