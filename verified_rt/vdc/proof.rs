//! Lemmas over the task-input and registered-view specifications.
use super::spec::{
    first_occurrence_map, first_seq_for_obj, obj_versions_access_set,
    obj_versions_match_registered_view, registered_version_from_view, task_spec_well_formed,
    unique_obj_ids,
};
use crate::framework::spec::sequential::access_count;
use crate::framework::types::*;
use vstd::imap::IMap;
use vstd::prelude::*;
use vstd::seq::Seq;

verus! {

/// Extending a task prefix adds exactly the appended object's access.
pub(super) proof fn lemma_access_set_push(prefix: Seq<ObjKey>, entry: ObjKey)
    ensures
        obj_versions_access_set(prefix.push(entry)) == obj_versions_access_set(prefix).insert(
            entry.0,
        ),
{
    let extended = prefix.push(entry);
    assert forall|obj: ObjId| #[trigger]
        obj_versions_access_set(extended).contains(obj) <==> obj_versions_access_set(
            prefix,
        ).contains(obj) || obj == entry.0 by {
        if obj_versions_access_set(extended).contains(obj) {
            let j = choose|j: int| 0 <= j < extended.len() && #[trigger] extended[j].0 == obj;
            if j < prefix.len() {
                assert(prefix[j].0 == obj);
            }
        } else if obj_versions_access_set(prefix).contains(obj) {
            let j = choose|j: int| 0 <= j < prefix.len() && #[trigger] prefix[j].0 == obj;
            assert(extended[j].0 == obj);
        } else if obj == entry.0 {
            assert(extended[prefix.len() as int].0 == obj);
        }
    }
    assert(obj_versions_access_set(extended) =~= obj_versions_access_set(prefix).insert(entry.0));
}

pub(crate) proof fn lemma_registered_match_entry_at_or_after_initial(
    registered: IMap<ObjId, SeqNum>,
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
    lemma_first_occurrence_entry(obj_versions, i);
    assert(first_occurrence_map(obj_versions)[obj] == registered_version_from_view(
        registered,
        obj,
    ));
    if registered.contains_key(obj) {
        assert(registered_version_from_view(registered, obj) == registered[obj]);
    } else {
        assert(registered_version_from_view(registered, obj).value == INITIAL_VERSION);
    }
}

/// With unique objects, each entry is its object's first occurrence.
pub(crate) proof fn lemma_first_occurrence_entry(obj_versions: Seq<(ObjId, SeqNum)>, i: int)
    requires
        unique_obj_ids(obj_versions),
        0 <= i < obj_versions.len(),
    ensures
        first_occurrence_map(obj_versions).contains_key(obj_versions[i].0),
        first_occurrence_map(obj_versions)[obj_versions[i].0] == obj_versions[i].1,
{
    let obj = obj_versions[i].0;
    assert(obj_versions_access_set(obj_versions).contains(obj)) by {
        assert(exists|j: int| 0 <= j < obj_versions.len() && #[trigger] obj_versions[j].0 == obj);
    }
    assert(first_seq_for_obj(obj_versions, obj) == obj_versions[i].1) by {
        assert forall|j: int| #![auto] 0 <= j < i implies obj_versions[j].0 != obj by {
            assert(obj_versions[j].0.id != obj_versions[i].0.id);
        }
    }
}

/// With unique objects, the first-occurrence map holds every entry.
pub(crate) proof fn lemma_first_occurrence_map(obj_versions: Seq<(ObjId, SeqNum)>)
    requires
        unique_obj_ids(obj_versions),
    ensures
        forall|i: int|
            #![trigger obj_versions[i]]
            0 <= i < obj_versions.len() ==> first_occurrence_map(obj_versions).contains_key(
                obj_versions[i].0,
            ) && first_occurrence_map(obj_versions)[obj_versions[i].0] == obj_versions[i].1,
{
    assert forall|i: int|
        #![trigger obj_versions[i]]
        0 <= i < obj_versions.len() implies first_occurrence_map(obj_versions).contains_key(
        obj_versions[i].0,
    ) && first_occurrence_map(obj_versions)[obj_versions[i].0] == obj_versions[i].1 by {
        lemma_first_occurrence_entry(obj_versions, i);
    }
}

} // verus!
