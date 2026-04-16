// Copyright (c) Mysten Labs, Inc.
// SPDX-License-Identifier: Apache-2.0
use std::collections::HashSet;

use crate::framework::types::*;
use vstd::map::Map;
use vstd::prelude::*;
use vstd::seq::Seq;
use vstd::set::Set;

verus! {

pub open spec fn task_spec_well_formed(obj_versions: Seq<(ObjId, SeqNum)>) -> bool {
    &&& unique_obj_ids(obj_versions)
    &&& forall|i: int| #![auto] 0 <= i < obj_versions.len() ==> obj_versions[i].1.can_advance()
}

pub open spec fn validate_obj_versions_prefix(
    obj_versions: Seq<(ObjId, SeqNum)>,
    prefix_len: int,
    seen: Set<u64>,
) -> bool {
    &&& 0 <= prefix_len <= obj_versions.len()
    &&& forall|k: int| #![auto] 0 <= k < prefix_len ==> obj_versions[k].1.can_advance()
    &&& forall|k: int, l: int|
        #![auto]
        0 <= k < l < prefix_len ==> obj_versions[k].0.id != obj_versions[l].0.id
    &&& seen == Set::new(
        |id: u64| exists|k: int| 0 <= k < prefix_len && #[trigger] obj_versions[k].0.id == id,
    )
}

proof fn lemma_seqnum_max_entry_violates_task_spec(obj_versions: Seq<(ObjId, SeqNum)>, i: int)
    requires
        0 <= i < obj_versions.len(),
        obj_versions[i].1.value == MAX_VERSION,
    ensures
        !task_spec_well_formed(obj_versions),
{
    assert(!(forall|k: int|
        #![auto]
        0 <= k < obj_versions.len() ==> obj_versions[k].1.can_advance()));
}

proof fn lemma_duplicate_obj_id_violates_task_spec(
    obj_versions: Seq<(ObjId, SeqNum)>,
    i: int,
    j: int,
)
    requires
        0 <= j < i < obj_versions.len(),
        obj_versions[j].0.id == obj_versions[i].0.id,
    ensures
        !task_spec_well_formed(obj_versions),
{
    assert(!unique_obj_ids(obj_versions));
}

/// Normalized task input for the verified runtime.
///
/// This is the one place where the runtime checks that an `obj_versions` list
/// has the shape the proof expects: one entry per object and no `MAX_VERSION`
/// sequence numbers.
pub struct TaskSpec {
    obj_versions: Vec<(ObjId, SeqNum)>,
}

impl TaskSpec {
    pub closed spec fn view(&self) -> Seq<(ObjId, SeqNum)> {
        self.obj_versions@
    }

    pub open spec fn well_formed(&self) -> bool {
        task_spec_well_formed(self.view())
    }

    fn validate_obj_versions(obj_versions: &Vec<(ObjId, SeqNum)>) -> (ok: bool)
        ensures
            ok == task_spec_well_formed(obj_versions@),
    {
        let mut seen: HashSet<u64> = HashSet::with_capacity(obj_versions.len());
        let mut i = 0usize;
        proof {
            assert(validate_obj_versions_prefix(obj_versions@, 0, seen@)) by {
                assert(0 <= 0 <= obj_versions@.len());
                assert(seen@ == Set::new(
                    |id: u64| exists|k: int| 0 <= k < 0 && #[trigger] obj_versions@[k].0.id == id,
                )) by {
                    assert forall|id: u64|
                        #![auto]
                        seen@.contains(id) == Set::new(
                            |id2: u64|
                                exists|k: int|
                                    0 <= k < 0 && #[trigger] obj_versions@[k].0.id == id2,
                        ).contains(id) by {}
                }
            }
        }
        while i < obj_versions.len()
            invariant
                validate_obj_versions_prefix(obj_versions@, i as int, seen@),
            decreases obj_versions.len() - i,
        {
            let obj_i = obj_versions[i].0;
            let seq_i = obj_versions[i].1;
            if seq_i.value == MAX_VERSION {
                proof {
                    lemma_seqnum_max_entry_violates_task_spec(obj_versions@, i as int);
                }
                return false;
            }
            let ghost seen_before = seen@;
            let already_seen = seen.contains(&obj_i.id);
            if already_seen {
                proof {
                    let j = choose|j: int|
                        0 <= j < i && #[trigger] obj_versions@[j].0.id == obj_i.id;
                    lemma_duplicate_obj_id_violates_task_spec(obj_versions@, i as int, j);
                }
                return false;
            }
            let inserted = seen.insert(obj_i.id);

            proof {
                assert(!seen_before.contains(obj_i.id));
                assert(inserted);
                assert(seen@ == seen_before.insert(obj_i.id));
                assert(validate_obj_versions_prefix(obj_versions@, (i + 1) as int, seen@)) by {
                    assert(0 <= (i + 1) as int <= obj_versions@.len());
                    assert forall|k: int|
                        #![auto]
                        0 <= k < (i + 1) as int implies obj_versions@[k].1.can_advance() by {
                        if k == i as int {
                            assert(obj_versions@[k].1 == seq_i);
                            assert(seq_i.can_advance());
                        }
                    }
                    assert forall|k: int, l: int|
                        #![auto]
                        0 <= k < l < (i + 1) as int implies obj_versions@[k].0.id
                        != obj_versions@[l].0.id by {
                        if l < i as int {
                        } else {
                            assert(l == i as int);
                            assert(seen_before.contains(obj_versions@[k].0.id)) by {
                                assert(0 <= k < i);
                            }
                            assert(obj_versions@[k].0.id != obj_i.id);
                        }
                    }
                    assert(seen@ == Set::new(
                        |id: u64|
                            exists|k: int|
                                0 <= k < (i + 1) as int && #[trigger] obj_versions@[k].0.id == id,
                    )) by {
                        assert forall|id: u64|
                            #![auto]
                            seen@.contains(id) == Set::new(
                                |id2: u64|
                                    exists|k: int|
                                        0 <= k < (i + 1) as int && #[trigger] obj_versions@[k].0.id
                                            == id2,
                            ).contains(id) by {
                            if seen@.contains(id) {
                                if id == obj_i.id {
                                    assert(exists|k: int|
                                        0 <= k < (i + 1) as int && #[trigger] obj_versions@[k].0.id
                                            == id) by {
                                        assert(obj_versions@[i as int].0.id == id);
                                    }
                                } else {
                                    let k = choose|k: int|
                                        0 <= k < i && #[trigger] obj_versions@[k].0.id == id;
                                    assert(0 <= k < (i + 1) as int);
                                }
                            } else if Set::new(
                                |id2: u64|
                                    exists|k: int|
                                        0 <= k < (i + 1) as int && #[trigger] obj_versions@[k].0.id
                                            == id2,
                            ).contains(id) {
                                let k = choose|k: int|
                                    0 <= k < (i + 1) as int && #[trigger] obj_versions@[k].0.id
                                        == id;
                                if k == i as int {
                                    assert(id == obj_i.id);
                                    assert(seen@.contains(id));
                                } else {
                                    assert(0 <= k < i);
                                    assert(seen_before.contains(id));
                                    assert(seen@.contains(id));
                                }
                            }
                        }
                    }
                }
            }
            i += 1;
        }

        proof {
            assert(i == obj_versions.len());
            assert(unique_obj_ids(obj_versions@)) by {
                assert forall|k: int, l: int|
                    #![auto]
                    0 <= k < l < obj_versions@.len() implies obj_versions@[k].0.id
                    != obj_versions@[l].0.id by {}
            }
            assert(task_spec_well_formed(obj_versions@));
        }
        true
    }

    pub fn try_new(obj_versions: Vec<(ObjId, SeqNum)>) -> (result: Option<Self>)
        ensures
            match result {
                Some(spec) => spec.view() == obj_versions@ && spec.well_formed(),
                None => !task_spec_well_formed(obj_versions@),
            },
    {
        if Self::validate_obj_versions(&obj_versions) {
            Some(TaskSpec { obj_versions })
        } else {
            None
        }
    }

    pub(crate) fn as_vec(&self) -> (result: &Vec<(ObjId, SeqNum)>)
        ensures
            result@ == self.view(),
    {
        &self.obj_versions
    }

    pub(crate) fn into_vec(self) -> (result: Vec<(ObjId, SeqNum)>)
        ensures
            result@ == self.view(),
    {
        self.obj_versions
    }
}

/// Internal uniqueness predicate for normalized task input.
pub open spec fn unique_obj_ids(obj_versions: Seq<(ObjId, SeqNum)>) -> bool {
    forall|i: int, j: int|
        #![auto]
        0 <= i < j < obj_versions.len() ==> obj_versions[i].0.id != obj_versions[j].0.id
}

/// The set of objects mentioned by one verified-runtime `obj_versions` list.
///
/// This intentionally collapses duplicate `(obj, seq)` entries to a pure object
/// set, matching the write-set view used by the ghost `register_task` model.
pub open spec fn obj_versions_write_set(obj_versions: Seq<(ObjId, SeqNum)>) -> Set<ObjId> {
    Set::new(
        |obj: ObjId|
            exists|i: int| 0 <= i < obj_versions.len() && #[trigger] obj_versions[i].0 == obj,
    )
}

/// The sequence number associated with `obj` in `obj_versions`.
///
/// With `TaskSpec` normalization, each object appears at most once, so
/// "first occurrence" is the only occurrence.
pub open spec fn first_seq_for_obj(obj_versions: Seq<(ObjId, SeqNum)>, obj: ObjId) -> SeqNum
    recommends
        obj_versions_write_set(obj_versions).contains(obj),
{
    let i = choose|i: int|
        0 <= i < obj_versions.len() && #[trigger] obj_versions[i].0 == obj && forall|j: int|
            #![auto]
            0 <= j < i ==> obj_versions[j].0 != obj;
    obj_versions[i].1
}

/// The defaulting registered-version view used by `TrustedVdc`.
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

/// Runtime version-consistency phrased directly over a `TrustedVdc` registered view.
pub open spec fn obj_versions_match_registered_view(
    registered: Map<ObjId, SeqNum>,
    obj_versions: Seq<(ObjId, SeqNum)>,
) -> bool {
    forall|obj: ObjId|
        #![auto]
        obj_versions_write_set(obj_versions).contains(obj) ==> first_occurrence_map(
            obj_versions,
        )[obj] == registered_version_from_view(registered, obj)
}

pub(crate) proof fn lemma_registered_match_entry_at_or_after_initial(
    registered: Map<ObjId, SeqNum>,
    obj_versions: Seq<(ObjId, SeqNum)>,
    i: int,
)
    requires
        task_spec_well_formed(obj_versions),
        obj_versions_match_registered_view(registered, obj_versions),
        0 <= i < obj_versions.len(),
        forall|obj: ObjId|
            #![auto]
            registered.contains_key(obj) ==> registered[obj].value >= INITIAL_VERSION,
    ensures
        obj_versions[i].1 == registered_version_from_view(registered, obj_versions[i].0),
        obj_versions[i].1.value >= INITIAL_VERSION,
{
    let obj = obj_versions[i].0;
    assert(obj_versions_write_set(obj_versions).contains(obj)) by {
        assert(exists|j: int| 0 <= j < obj_versions.len() && #[trigger] obj_versions[j].0 == obj);
    }
    assert(first_occurrence_map(obj_versions)[obj] == registered_version_from_view(
        registered,
        obj,
    ));
    assert(first_occurrence_map(obj_versions)[obj] == obj_versions[i].1) by {
        assert(first_seq_for_obj(obj_versions, obj) == obj_versions[i].1) by {
            assert(0 <= i < obj_versions.len() && obj_versions[i].0 == obj);
            assert forall|j: int| #![auto] 0 <= j < i implies obj_versions[j].0 != obj by {
                assert(obj_versions[j].0.id != obj_versions[i].0.id);
            }
        }
    }
    if registered.contains_key(obj) {
        assert(registered_version_from_view(registered, obj) == registered[obj]);
    } else {
        assert(registered_version_from_view(registered, obj).value == INITIAL_VERSION);
    }
}

/// Ghost post-state of the registered view after one verified-runtime registration.
pub open spec fn registered_view_after_verified_rt_registration(
    old_registered: Map<ObjId, SeqNum>,
    new_registered: Map<ObjId, SeqNum>,
    obj_versions: Seq<(ObjId, SeqNum)>,
) -> bool
    recommends
        forall|obj: ObjId|
            #![auto]
            obj_versions_write_set(obj_versions).contains(obj) ==> registered_version_from_view(
                old_registered,
                obj,
            ).value < MAX_VERSION,
{
    &&& new_registered.dom() == old_registered.dom().union(obj_versions_write_set(obj_versions))
    &&& forall|obj: ObjId|
        #![auto]
        obj_versions_write_set(obj_versions).contains(obj) ==> new_registered.contains_key(obj)
            && new_registered[obj] == registered_version_from_view(old_registered, obj).next_spec()
    &&& forall|obj: ObjId|
        #![auto]
        !obj_versions_write_set(obj_versions).contains(obj) && old_registered.contains_key(obj)
            ==> new_registered.contains_key(obj) && new_registered[obj] == old_registered[obj]
}

/// The exact registered-view map after one verified-runtime registration.
pub open spec fn registered_view_after_verified_rt_registration_fn(
    old_registered: Map<ObjId, SeqNum>,
    obj_versions: Seq<(ObjId, SeqNum)>,
) -> Map<ObjId, SeqNum> {
    Map::new(
        |obj: ObjId|
            old_registered.contains_key(obj) || obj_versions_write_set(obj_versions).contains(obj),
        |obj: ObjId|
            if obj_versions_write_set(obj_versions).contains(obj) {
                registered_version_from_view(old_registered, obj).next_spec()
            } else {
                old_registered[obj]
            },
    )
}

pub(crate) proof fn lemma_registered_view_after_verified_rt_registration_fn(
    old_registered: Map<ObjId, SeqNum>,
    new_registered: Map<ObjId, SeqNum>,
    obj_versions: Seq<(ObjId, SeqNum)>,
)
    requires
        registered_view_after_verified_rt_registration(
            old_registered,
            new_registered,
            obj_versions,
        ),
    ensures
        new_registered == registered_view_after_verified_rt_registration_fn(
            old_registered,
            obj_versions,
        ),
{
    let fn_map = registered_view_after_verified_rt_registration_fn(old_registered, obj_versions);
    assert(new_registered =~= fn_map) by {
        assert forall|obj: ObjId|
            #![auto]
            fn_map.contains_key(obj) implies new_registered.contains_key(obj) by {
            // fn_map.dom() == old_registered.dom().union(write_set)
            // new_registered.dom() == old_registered.dom().union(write_set) (from predicate clause 1)
        }
        assert forall|obj: ObjId|
            #![auto]
            new_registered.contains_key(obj) implies fn_map.contains_key(obj) by {
            // new_registered.dom() == old_registered.dom().union(write_set) == fn_map.dom()
        }
        assert forall|obj: ObjId|
            #![auto]
            new_registered.contains_key(obj) implies new_registered[obj] == fn_map[obj] by {
            if obj_versions_write_set(obj_versions).contains(obj) {
                assert(new_registered[obj] == registered_version_from_view(
                    old_registered,
                    obj,
                ).next_spec());
            } else {
                assert(old_registered.contains_key(obj));
                assert(new_registered[obj] == old_registered[obj]);
            }
        }
    }
}

/// The per-object first-occurrence map induced by verified-runtime dedup.
pub open spec fn first_occurrence_map(obj_versions: Seq<(ObjId, SeqNum)>) -> Map<ObjId, SeqNum> {
    Map::new(
        |obj: ObjId| obj_versions_write_set(obj_versions).contains(obj),
        |obj: ObjId| first_seq_for_obj(obj_versions, obj),
    )
}

/// All task slots are prior slots — initial-version cells are pre-published
/// at init time and acquired via `wait_and_take` the same as any other slot.
pub(crate) open spec fn prior_slot_seq(obj_versions: Seq<(ObjId, SeqNum)>) -> Seq<(ObjId, SeqNum)> {
    obj_versions
}

pub(crate) proof fn lemma_prior_slot_seq_entry_obj(obj_versions: Seq<(ObjId, SeqNum)>, i: int)
    requires
        0 <= i < prior_slot_seq(obj_versions).len(),
    ensures
        obj_versions_write_set(obj_versions).contains(prior_slot_seq(obj_versions)[i].0),
{
    // prior_slot_seq == obj_versions, so prior_slot_seq(obj_versions)[i] == obj_versions[i]
    let obj = obj_versions[i].0;
    assert(obj_versions_write_set(obj_versions).contains(obj)) by {
        assert(exists|j: int| 0 <= j < obj_versions.len() && #[trigger] obj_versions[j].0 == obj);
    }
}

pub(crate) proof fn lemma_prior_slot_seq_entry(obj_versions: Seq<(ObjId, SeqNum)>, i: int)
    requires
        0 <= i < prior_slot_seq(obj_versions).len(),
    ensures
        exists|j: int|
            0 <= j < obj_versions.len() && obj_versions[j] == prior_slot_seq(obj_versions)[i],
{
    // prior_slot_seq == obj_versions; witnessed by j = i
    assert(0 <= i < obj_versions.len() && obj_versions[i] == prior_slot_seq(obj_versions)[i]);
}

/// The concrete successor-slot sequence for `obj_versions`.
pub(crate) open spec fn next_slot_seq(obj_versions: Seq<(ObjId, SeqNum)>) -> Seq<(ObjId, SeqNum)>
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

pub(crate) proof fn lemma_next_slot_seq_len(obj_versions: Seq<(ObjId, SeqNum)>)
    ensures
        next_slot_seq(obj_versions).len() == obj_versions.len(),
    decreases obj_versions.len(),
{
    if obj_versions.len() == 0 {
        assert(next_slot_seq(obj_versions) == Seq::<(ObjId, SeqNum)>::empty());
    } else {
        let prefix = obj_versions.take(obj_versions.len() - 1);
        let last = obj_versions[obj_versions.len() - 1];
        // next_slot_seq(obj_versions) == next_slot_seq(prefix).push((last.0, last.1.next_spec()))
        assert(next_slot_seq(obj_versions) == next_slot_seq(prefix).push(
            (last.0, last.1.next_spec()),
        ));
        lemma_next_slot_seq_len(prefix);
        // next_slot_seq(prefix).len() == prefix.len() == obj_versions.len() - 1
        // so next_slot_seq(obj_versions).len() == obj_versions.len() - 1 + 1 == obj_versions.len()
        assert(next_slot_seq(obj_versions).len() == next_slot_seq(prefix).len() + 1);
        assert(prefix.len() == obj_versions.len() - 1);
    }
}

pub(crate) proof fn lemma_next_slot_seq_entry(obj_versions: Seq<(ObjId, SeqNum)>, i: int)
    requires
        0 <= i < next_slot_seq(obj_versions).len(),
    ensures
        next_slot_seq(obj_versions)[i].0 == obj_versions[i].0,
        next_slot_seq(obj_versions)[i].1 == obj_versions[i].1.next_spec(),
    decreases obj_versions.len(),
{
    if obj_versions.len() == 0 {
        // 0 <= i < 0 is vacuously false
    } else {
        let prefix = obj_versions.take(obj_versions.len() - 1);
        let last = obj_versions[obj_versions.len() - 1];
        // next_slot_seq(obj_versions) == next_slot_seq(prefix).push((last.0, last.1.next_spec()))
        assert(next_slot_seq(obj_versions) == next_slot_seq(prefix).push(
            (last.0, last.1.next_spec()),
        ));
        lemma_next_slot_seq_len(prefix);
        // prefix.len() == obj_versions.len() - 1
        if i < prefix.len() {
            // Recurse on prefix
            lemma_next_slot_seq_entry(prefix, i);
            // next_slot_seq(prefix)[i] == (prefix[i].0, prefix[i].1.next_spec())
            // pushed seq at index i == prefix seq at index i (since i < prefix_seq.len())
            assert(next_slot_seq(obj_versions)[i] == next_slot_seq(prefix)[i]);
            // prefix[i] == obj_versions[i] since i < prefix.len()
            assert(prefix[i] == obj_versions[i]);
        } else {
            // i == obj_versions.len() - 1, which equals next_slot_seq(prefix).len()
            assert(i == prefix.len());
            // The last element of the pushed sequence is (last.0, last.1.next_spec())
            assert(next_slot_seq(obj_versions)[i] == (last.0, last.1.next_spec()));
            // last == obj_versions[i]
            assert(last == obj_versions[i]);
        }
    }
}

pub(crate) proof fn lemma_prior_slot_seq_unique(obj_versions: Seq<(ObjId, SeqNum)>)
    requires
        unique_obj_ids(obj_versions),
    ensures
        forall|i: int, j: int|
            #![auto]
            0 <= i < j < prior_slot_seq(obj_versions).len() ==> prior_slot_seq(obj_versions)[i]
                != prior_slot_seq(obj_versions)[j],
{
    // prior_slot_seq == obj_versions; distinct entries from unique_obj_ids
    assert forall|i: int, j: int| #![auto] 0 <= i < j < obj_versions.len() implies obj_versions[i]
        != obj_versions[j] by {
        assert(obj_versions[i].0.id != obj_versions[j].0.id);
    }
}

pub(crate) proof fn lemma_next_slot_seq_unique(obj_versions: Seq<(ObjId, SeqNum)>)
    requires
        unique_obj_ids(obj_versions),
    ensures
        forall|i: int, j: int|
            #![auto]
            0 <= i < j < next_slot_seq(obj_versions).len() ==> next_slot_seq(obj_versions)[i]
                != next_slot_seq(obj_versions)[j],
{
    lemma_next_slot_seq_len(obj_versions);
    assert forall|i: int, j: int|
        #![auto]
        0 <= i < j < next_slot_seq(obj_versions).len() implies next_slot_seq(obj_versions)[i]
        != next_slot_seq(obj_versions)[j] by {
        lemma_next_slot_seq_entry(obj_versions, i);
        lemma_next_slot_seq_entry(obj_versions, j);
        assert(obj_versions[i].0.id != obj_versions[j].0.id);
        assert(next_slot_seq(obj_versions)[i].0.id != next_slot_seq(obj_versions)[j].0.id);
    }
}

} // verus!
