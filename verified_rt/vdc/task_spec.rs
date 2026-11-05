//! Validated task input for the verified runtime.
use super::spec::{task_spec_well_formed, unique_obj_ids};
use crate::framework::types::*;
use vstd::prelude::*;
use vstd::seq::Seq;

verus! {

pub open spec fn validate_obj_versions_prefix(
    obj_versions: Seq<(ObjId, SeqNum)>,
    prefix_len: int,
    seen: Seq<u64>,
) -> bool {
    &&& 0 <= prefix_len <= obj_versions.len()
    &&& forall|k: int| #![auto] 0 <= k < prefix_len ==> obj_versions[k].1.can_advance()
    &&& forall|k: int, l: int|
        #![auto]
        0 <= k < l < prefix_len ==> obj_versions[k].0.id != obj_versions[l].0.id
    &&& seen.len() == prefix_len
    &&& forall|k: int| #![auto] 0 <= k < prefix_len ==> seen[k] == obj_versions[k].0.id
}

/// Linear membership scan, used by `validate_obj_versions` once ids stop increasing.
fn seen_contains(seen: &Vec<u64>, id: u64) -> (found: bool)
    ensures
        found == (exists|k: int| 0 <= k < seen@.len() && #[trigger] seen@[k] == id),
{
    let mut j = 0usize;
    while j < seen.len()
        invariant
            j <= seen.len(),
            forall|k: int| #![auto] 0 <= k < j as int ==> seen@[k] != id,
        decreases seen.len() - j,
    {
        if seen[j] == id {
            proof {
                assert(seen@[j as int] == id);
            }
            return true;
        }
        j += 1;
    }
    false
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

    #[verifier::type_invariant]
    pub open spec fn well_formed(&self) -> bool {
        task_spec_well_formed(self.view())
    }

    fn validate_obj_versions(obj_versions: &Vec<(ObjId, SeqNum)>) -> (ok: bool)
        ensures
            ok == task_spec_well_formed(obj_versions@),
    {
        let mut seen: Vec<u64> = Vec::with_capacity(obj_versions.len());
        // While ids strictly increase, a new id exceeds every seen one, so no scan is needed.
        let mut sorted = true;
        let mut i = 0usize;
        while i < obj_versions.len()
            invariant
                i <= obj_versions.len(),
                validate_obj_versions_prefix(obj_versions@, i as int, seen@),
                sorted && i > 0 ==> forall|k: int| 0 <= k < i ==> #[trigger] seen@[k] <= seen@[i - 1],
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
            if !(sorted && (i == 0 || seen[i - 1] < obj_i.id)) {
                sorted = false;
                if seen_contains(&seen, obj_i.id) {
                    proof {
                        let j = choose|j: int| 0 <= j < seen@.len() && #[trigger] seen@[j] == obj_i.id;
                        assert(seen@[j] == obj_versions@[j].0.id);
                        lemma_duplicate_obj_id_violates_task_spec(obj_versions@, i as int, j);
                    }
                    return false;
                }
            }
            assert(forall|k: int| 0 <= k < i ==> #[trigger] seen@[k] != obj_i.id);
            let ghost seen_before = seen@;
            seen.push(obj_i.id);
            proof {
                assert(seen@ == seen_before.push(obj_i.id));
                assert forall|k: int|
                    #![auto]
                    0 <= k < (i + 1) as int implies obj_versions@[k].1.can_advance() by {
                    if k == i as int {
                        assert(obj_versions@[k].1 == seq_i);
                    }
                }
                assert forall|k: int, l: int|
                    #![auto]
                    0 <= k < l < (i + 1) as int implies obj_versions@[k].0.id
                    != obj_versions@[l].0.id by {
                    if l == i as int {
                        assert(seen_before[k] == obj_versions@[k].0.id);
                        assert(seen_before[k] != obj_i.id);
                        assert(obj_versions@[l].0.id == obj_i.id);
                    }
                }
                assert forall|k: int| #![auto] 0 <= k < (i + 1) as int implies seen@[k]
                    == obj_versions@[k].0.id by {
                    if k < i as int {
                        assert(seen@[k] == seen_before[k]);
                    } else {
                        assert(k == i as int);
                        assert(seen@[k] == obj_i.id);
                    }
                }
            }
            i += 1;
        }

        proof {
            assert(i == obj_versions.len());
            assert(unique_obj_ids(obj_versions@));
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

} // verus!
