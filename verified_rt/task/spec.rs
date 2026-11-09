//! Specifications for task registration and object authorities.
use std::sync::Arc;

use crate::framework::permissions::ObjInvariant;
use crate::framework::spec::task::{apply_writes, reads_determine_output, TaskSemantics};
use crate::framework::store::{objs_of, CommitStore, ReadWrite, StoreHandle};
use crate::framework::types::*;
use crate::verified_rt::vdc::{task_spec_well_formed, TaskCells};
use vstd::imap::IMap;
use vstd::prelude::*;
use vstd::seq::Seq;

verus! {

/// One task's dependency cells and authority handles, aligned in task order.
pub(super) struct TaskRegistration {
    pub(super) cells: TaskCells,
    pub(super) authority_handles: Tracked<Seq<Arc<ObjInvariant>>>,
}

impl TaskRegistration {
    /// Registration binds every cell and capability to this task's objects and authorities.
    pub(super) open spec fn wf(
        self,
        obj_versions: Seq<(ObjId, SeqNum)>,
        auth_ids: IMap<ObjId, AuthorityId>,
        ids: IMap<ObjKey, InstanceId>,
    ) -> bool {
        &&& task_spec_well_formed(obj_versions)
        &&& self.cells.matches(obj_versions, auth_ids, ids)
        &&& self.authority_handles@.len() == obj_versions.len()
        &&& forall|i: int|
            #![trigger self.authority_handles@[i].constant()]
            #![trigger obj_versions[i]]
            0 <= i < obj_versions.len() ==> auth_ids.contains_key(obj_versions[i].0)
                && self.authority_handles@[i].constant() == (
                obj_versions[i].0,
                auth_ids[obj_versions[i].0],
            )
        &&& forall|i: int|
            #![auto]
            0 <= i < self.cells.prior_cells.len() ==> self.cells.prior_cells[i].accepts_input(
                self.cells.prior_take_caps@[i],
                self.cells.initial_permits@,
            )
    }
}

/// Successor slots are the declared objects at their next versions, each with an authority.
pub(super) open spec fn successor_slots(
    outputs: IMap<ObjKey, InstanceId>,
    versions: IMap<ObjId, SeqNum>,
    auth_ids: IMap<ObjId, AuthorityId>,
) -> bool {
    &&& forall|slot: ObjKey| #[trigger]
        outputs.contains_key(slot) <==> versions.contains_key(slot.0) && slot.1
            == versions[slot.0].next_spec()
    &&& forall|obj: ObjId| #[trigger]
        versions.contains_key(obj) ==> versions[obj].can_advance() && auth_ids.contains_key(obj)
}

/// What a worker proves before it completes: the task's output depends only on its declared
/// objects, and at each one's next version the store holds the task's writes applied to its inputs.
pub open spec fn committed<S: CommitStore, R>(
    store: StoreHandle<S, ReadWrite>,
    auth_ids: IMap<ObjId, AuthorityId>,
    versions: IMap<ObjId, SeqNum>,
    task: TaskSemantics<S::Value, R>,
) -> bool {
    let inputs = store.values_at(auth_ids, versions);
    &&& reads_determine_output(task, inputs, versions.dom())
    &&& store.values_at(auth_ids, versions.map_values(|v: SeqNum| v.next_spec())) == apply_writes(
        inputs,
        task(inputs).writes,
    )
}

pub open spec fn task_authority_handles(
    authority_handles: IMap<ObjId, Arc<ObjInvariant>>,
    obj_versions: Seq<(ObjId, SeqNum)>,
) -> Seq<Arc<ObjInvariant>>
    recommends
        forall|obj: ObjId|
            objs_of(obj_versions).contains(obj) ==> authority_handles.contains_key(obj),
{
    Seq::new(obj_versions.len(), |i: int| authority_handles[obj_versions[i].0])
}

} // verus!
