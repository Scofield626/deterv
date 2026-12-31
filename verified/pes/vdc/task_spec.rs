//! Validated task input for the verified runtime.
use super::spec::task_spec_well_formed;
use crate::framework::types::*;
use vstd::prelude::*;
use vstd::seq::Seq;

verus! {

/// Whether an entry before `end` has object id `id`.
fn contains_id(obj_versions: &Vec<(ObjId, SeqNum)>, end: usize, id: u64) -> (found: bool)
    requires
        end <= obj_versions.len(),
    ensures
        found == (exists|k: int| 0 <= k < end && #[trigger] obj_versions@[k].0.id == id),
{
    let mut j = 0usize;
    while j < end
        invariant
            j <= end <= obj_versions.len(),
            forall|k: int| 0 <= k < j ==> #[trigger] obj_versions@[k].0.id != id,
        decreases end - j,
    {
        if obj_versions[j].0.id == id {
            return true;
        }
        j += 1;
    }
    false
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
        // While ids strictly increase, a new id exceeds every earlier one, so no scan is needed.
        let mut sorted = true;
        let mut i = 0usize;
        while i < obj_versions.len()
            invariant
                i <= obj_versions.len(),
                forall|k: int| #![auto] 0 <= k < i ==> obj_versions@[k].1.can_advance(),
                forall|k: int, l: int|
                    #![auto]
                    0 <= k < l < i ==> obj_versions@[k].0.id != obj_versions@[l].0.id,
                sorted && i > 0 ==> forall|k: int|
                    0 <= k < i ==> #[trigger] obj_versions@[k].0.id <= obj_versions@[i - 1].0.id,
            decreases obj_versions.len() - i,
        {
            let (obj_i, seq_i) = obj_versions[i];
            if seq_i.value == MAX_VERSION {
                return false;
            }
            if !(sorted && (i == 0 || obj_versions[i - 1].0.id < obj_i.id)) {
                sorted = false;
                if contains_id(obj_versions, i, obj_i.id) {
                    return false;
                }
            }
            i += 1;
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
