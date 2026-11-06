//! Lemmas over the task-input, dependency-slot, and registered-view specifications.
use super::spec::VdcState;
use super::spec::{
    first_occurrence_map, first_seq_for_obj, next_slot_seq, obj_versions_access_set,
    obj_versions_match_registered_view, prior_slot_seq, registered_version_from_view,
    registered_view_after_verified_rt_registration,
    registered_view_after_verified_rt_registration_fn, task_spec_well_formed, unique_obj_ids,
    version_after,
};
use crate::framework::proof::sequential::{
    lemma_access_count_take, lemma_last_accessor, lemma_seq_exec_version_is_access_count,
};
use crate::framework::spec::sequential::{access_count, sequential_execution, Transaction};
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

pub(crate) proof fn lemma_registered_view_after_verified_rt_registration_fn(
    old_registered: IMap<ObjId, SeqNum>,
    new_registered: IMap<ObjId, SeqNum>,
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
            // fn_map.dom() == old_registered.dom().union(access_set)
            // new_registered.dom() == old_registered.dom().union(access_set) (from predicate clause 1)
        }
        assert forall|obj: ObjId|
            #![auto]
            new_registered.contains_key(obj) implies fn_map.contains_key(obj) by {
            // new_registered.dom() == old_registered.dom().union(access_set) == fn_map.dom()
        }
        assert forall|obj: ObjId|
            #![auto]
            new_registered.contains_key(obj) implies new_registered[obj] == fn_map[obj] by {
            if obj_versions_access_set(obj_versions).contains(obj) {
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

pub(crate) proof fn lemma_prior_slot_seq_entry_obj(obj_versions: Seq<(ObjId, SeqNum)>, i: int)
    requires
        0 <= i < prior_slot_seq(obj_versions).len(),
    ensures
        obj_versions_access_set(obj_versions).contains(prior_slot_seq(obj_versions)[i].0),
{
    // prior_slot_seq == obj_versions, so prior_slot_seq(obj_versions)[i] == obj_versions[i]
    let obj = obj_versions[i].0;
    assert(obj_versions_access_set(obj_versions).contains(obj)) by {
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

/// The task at `p` advances each object it accesses by one version and keeps the others.
pub(crate) proof fn lemma_version_step(log: Seq<Transaction>, p: int, obj: ObjId)
    requires
        0 <= p < log.len(),
        INITIAL_VERSION + access_count(log, obj) <= MAX_VERSION,
    ensures
        version_after(log, p + 1, obj) == if log[p].access_set.contains(obj) {
            version_after(log, p, obj).next_spec()
        } else {
            version_after(log, p, obj)
        },
        log[p].access_set.contains(obj) ==> version_after(log, p, obj).can_advance(),
{
    lemma_access_count_take(log, p + 1, obj);
    assert(log.take(p + 1).drop_last() =~= log.take(p));
    assert(log.take(p + 1).last() == log[p]);
}

impl VdcState {
    /// The next registered access consumes the reference prefix's version.
    pub(crate) proof fn lemma_registered_input_version(self, obj: ObjId)
        requires
            self.wf(),
        ensures
            registered_version_from_view(self.registered(), obj) == sequential_execution(
                self.log(),
            ).get_version(obj),
            match crate::framework::spec::sequential::last_accessor(self.log(), obj) {
                None => registered_version_from_view(self.registered(), obj).value
                    == INITIAL_VERSION,
                Some(p) => registered_version_from_view(self.registered(), obj).value
                    == INITIAL_VERSION + access_count(self.log().take(p), obj) + 1,
            },
    {
        lemma_last_accessor(self.log(), obj);
        lemma_seq_exec_version_is_access_count(self.log(), obj);
    }
}

} // verus!
