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
    &&& forall|i: int| 0 <= i < obj_versions.len() ==> obj_versions[i].1.value < u64::MAX
}

proof fn lemma_seqnum_max_entry_violates_task_spec(obj_versions: Seq<(ObjId, SeqNum)>, i: int)
    requires
        0 <= i < obj_versions.len(),
        obj_versions[i].1.value == u64::MAX,
    ensures
        !task_spec_well_formed(obj_versions),
{
    assert(!(forall|k: int| 0 <= k < obj_versions.len() ==> obj_versions[k].1.value < u64::MAX));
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
/// has the shape the proof expects: one entry per object and no `u64::MAX`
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
        while i < obj_versions.len()
            invariant
                i <= obj_versions.len(),
                forall|k: int| 0 <= k < i ==> obj_versions@[k].1.value < u64::MAX,
                forall|k: int, l: int|
                    0 <= k < l < i ==> obj_versions@[k].0.id != obj_versions@[l].0.id,
                seen@ == Set::new(
                    |id: u64| exists|k: int| 0 <= k < i && obj_versions@[k].0.id == id,
                ),
            decreases obj_versions.len() - i,
        {
            let obj_i = obj_versions[i].0;
            let seq_i = obj_versions[i].1;
            if seq_i.value == u64::MAX {
                proof {
                    lemma_seqnum_max_entry_violates_task_spec(obj_versions@, i as int);
                }
                return false;
            }
            let ghost seen_before = seen@;
            let already_seen = seen.contains(&obj_i.id);
            if already_seen {
                proof {
                    let j = choose|j: int| 0 <= j < i && obj_versions@[j].0.id == obj_i.id;
                    lemma_duplicate_obj_id_violates_task_spec(obj_versions@, i as int, j);
                }
                return false;
            }
            let inserted = seen.insert(obj_i.id);

            proof {
                assert(!seen_before.contains(obj_i.id));
                assert(inserted);
                assert(seen@ == seen_before.insert(obj_i.id));
                assert forall|k: int| 0 <= k < (i + 1) as int implies obj_versions@[k].1.value
                    < u64::MAX by {
                    if k == i as int {
                        assert(obj_versions@[k].1 == seq_i);
                        assert(seq_i.value < u64::MAX);
                    }
                }
                assert forall|k: int, l: int|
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
                    |id: u64| exists|k: int| 0 <= k < (i + 1) as int && obj_versions@[k].0.id == id,
                )) by {
                    assert forall|id: u64|
                        seen@.contains(id) == Set::new(
                            |id2: u64|
                                exists|k: int|
                                    0 <= k < (i + 1) as int && obj_versions@[k].0.id == id2,
                        ).contains(id) by {
                        if seen@.contains(id) {
                            if id == obj_i.id {
                                assert(exists|k: int|
                                    0 <= k < (i + 1) as int && obj_versions@[k].0.id == id) by {
                                    assert(obj_versions@[i as int].0.id == id);
                                }
                            } else {
                                let k = choose|k: int| 0 <= k < i && obj_versions@[k].0.id == id;
                                assert(0 <= k < (i + 1) as int);
                            }
                        } else if Set::new(
                            |id2: u64|
                                exists|k: int|
                                    0 <= k < (i + 1) as int && obj_versions@[k].0.id == id2,
                        ).contains(id) {
                            let k = choose|k: int|
                                0 <= k < (i + 1) as int && obj_versions@[k].0.id == id;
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
            i += 1;
        }

        proof {
            assert(i == obj_versions.len());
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
        0 <= i < j < obj_versions.len() ==> obj_versions[i].0.id != obj_versions[j].0.id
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
/// With `TaskSpec` normalization, each object appears at most once, so
/// "first occurrence" is the only occurrence.
pub open spec fn first_seq_for_obj(obj_versions: Seq<(ObjId, SeqNum)>, obj: ObjId) -> SeqNum
    recommends
        obj_versions_write_set(obj_versions).contains(obj),
{
    let i = choose|i: int|
        0 <= i < obj_versions.len() && obj_versions[i].0 == obj && forall|j: int|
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
        obj_versions_write_set(obj_versions).contains(obj) ==> first_occurrence_map(
            obj_versions,
        )[obj] == registered_version_from_view(registered, obj)
}

/// Ghost post-state of the registered view after one verified-runtime registration.
pub open spec fn registered_view_after_verified_rt_registration(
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

pub(crate) proof fn lemma_registered_view_after_written_obj(
    old_registered: Map<ObjId, SeqNum>,
    new_registered: Map<ObjId, SeqNum>,
    obj_versions: Seq<(ObjId, SeqNum)>,
    obj: ObjId,
)
    requires
        forall|o: ObjId|
            obj_versions_write_set(obj_versions).contains(o) ==> registered_version_from_view(
                old_registered,
                o,
            ).value < u64::MAX,
        registered_view_after_verified_rt_registration(
            old_registered,
            new_registered,
            obj_versions,
        ),
        obj_versions_write_set(obj_versions).contains(obj),
    ensures
        new_registered.contains_key(obj),
        new_registered[obj] == registered_version_from_view(old_registered, obj).next_spec(),
{
    reveal_with_fuel(registered_view_after_verified_rt_registration, 1);
    assert(obj_versions_write_set(obj_versions).contains(obj));
    assert(new_registered.contains_key(obj) && new_registered[obj] == registered_version_from_view(
        old_registered,
        obj,
    ).next_spec()) by {
        assert(registered_view_after_verified_rt_registration(
            old_registered,
            new_registered,
            obj_versions,
        ));
    }
}

/// The per-object first-occurrence map induced by verified-runtime dedup.
pub open spec fn first_occurrence_map(obj_versions: Seq<(ObjId, SeqNum)>) -> Map<ObjId, SeqNum> {
    Map::new(
        |obj: ObjId| obj_versions_write_set(obj_versions).contains(obj),
        |obj: ObjId| first_seq_for_obj(obj_versions, obj),
    )
}

pub(crate) proof fn lemma_task_spec_entry_matches_first_occurrence(
    obj_versions: Seq<(ObjId, SeqNum)>,
    i: int,
)
    requires
        task_spec_well_formed(obj_versions),
        0 <= i < obj_versions.len(),
    ensures
        first_occurrence_map(obj_versions)[obj_versions[i].0] == obj_versions[i].1,
{
    let obj = obj_versions[i].0;
    assert(obj_versions_write_set(obj_versions).contains(obj)) by {
        assert(0 <= i < obj_versions.len());
        assert(obj_versions[i].0 == obj);
    }
    let j = choose|j: int|
        0 <= j < obj_versions.len() && obj_versions[j].0 == obj && forall|k: int|
            0 <= k < j ==> obj_versions[k].0 != obj;
    assert(0 <= j < obj_versions.len());
    assert(obj_versions[j].0 == obj);
    assert(j == i) by {
        if j < i {
            assert(obj_versions[j].0.id != obj_versions[i].0.id);
            assert(obj_versions[j].0 == obj);
            assert(obj_versions[i].0 == obj);
        } else if i < j {
            assert(obj_versions[i].0.id != obj_versions[j].0.id);
            assert(obj_versions[j].0 == obj);
            assert(obj_versions[i].0 == obj);
        }
    }
}

/// The concrete prior-slot sequence contains exactly the non-initial
/// `(obj, seq)` entries from `obj_versions`.
pub(crate) open spec fn prior_slot_seq(obj_versions: Seq<(ObjId, SeqNum)>) -> Seq<(ObjId, SeqNum)>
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

} // verus!
