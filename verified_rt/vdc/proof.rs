//! Lemmas over the task-input and registered-view specifications.
use super::spec::{
    declared_versions, obj_versions_match_registered_view, registered_version_from_view,
    task_spec_well_formed,
};
use crate::framework::store::objs_of;
use crate::framework::types::*;
use vstd::imap::IMap;
use vstd::prelude::*;
use vstd::seq::Seq;

verus! {

/// Extending a task prefix adds exactly the appended object's access.
pub(super) proof fn lemma_access_set_push(prefix: Seq<ObjKey>, entry: ObjKey)
    ensures
        objs_of(prefix.push(entry)) == objs_of(prefix).insert(entry.0),
{
    let extended = prefix.push(entry);
    assert forall|obj: ObjId| #[trigger]
        objs_of(extended).contains(obj) <==> objs_of(prefix).contains(obj) || obj == entry.0 by {
        if objs_of(extended).contains(obj) {
            let j = choose|j: int| 0 <= j < extended.len() && #[trigger] extended[j].0 == obj;
            if j < prefix.len() {
                assert(prefix[j].0 == obj);
            }
        } else if objs_of(prefix).contains(obj) {
            let j = choose|j: int| 0 <= j < prefix.len() && #[trigger] prefix[j].0 == obj;
            assert(extended[j].0 == obj);
        } else if obj == entry.0 {
            assert(extended[prefix.len() as int].0 == obj);
        }
    }
    assert(objs_of(extended) =~= objs_of(prefix).insert(entry.0));
}

/// Each entry declares its object's registered version.
pub(crate) proof fn lemma_registered_entry(
    registered: IMap<ObjId, SeqNum>,
    obj_versions: Seq<(ObjId, SeqNum)>,
    i: int,
)
    requires
        task_spec_well_formed(obj_versions),
        obj_versions_match_registered_view(registered, obj_versions),
        0 <= i < obj_versions.len(),
    ensures
        obj_versions[i].1 == registered_version_from_view(registered, obj_versions[i].0),
{
    lemma_declared_versions(obj_versions);
}

/// With unique objects, each entry is its object's declared version.
pub(crate) proof fn lemma_declared_versions(obj_versions: Seq<(ObjId, SeqNum)>)
    requires
        task_spec_well_formed(obj_versions),
    ensures
        forall|i: int|
            #![trigger obj_versions[i]]
            0 <= i < obj_versions.len() ==> declared_versions(obj_versions).contains_key(
                obj_versions[i].0,
            ) && declared_versions(obj_versions)[obj_versions[i].0] == obj_versions[i].1,
{
}

} // verus!
