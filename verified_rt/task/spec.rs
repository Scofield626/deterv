//! Specifications for task registration and object authorities.
use std::sync::Arc;

use crate::framework::permissions::ObjInvariant;
use crate::framework::spec::sequential::log_task_ids;
use crate::framework::spec::task::{apply_writes, reads_determine_output, TaskSemantics};
use crate::framework::spec::versions::advance_head;
use crate::framework::store::{CommitStore, ReadWrite, StoreHandle};
use crate::framework::types::*;
use crate::verified_rt::authority_cell::{AuthorityCell, PriorCell};
use crate::verified_rt::vdc::{
    next_slot_seq, obj_versions_access_set, obj_versions_match_registered_view, prior_slot_seq,
    task_spec_well_formed, VdcState, VerifiedRtExecHandleBundle,
};
use vstd::imap::IMap;
use vstd::prelude::*;
use vstd::seq::Seq;

verus! {

/// One task's dependency cells and authority handles, aligned in task order.
pub(super) struct TaskRegistration {
    pub(super) exec_bundle: VerifiedRtExecHandleBundle,
    pub(super) authority_handles: Tracked<Seq<Arc<ObjInvariant>>>,
}

impl TaskRegistration {
    /// Registration binds every cell and capability to this task's objects and authorities.
    pub(super) open spec fn wf(self, obj_versions: Seq<(ObjId, SeqNum)>) -> bool {
        &&& task_spec_well_formed(obj_versions)
        &&& self.authority_handles@.len() == obj_versions.len()
        &&& self.exec_bundle.prior_cells.len() == obj_versions.len()
        &&& self.exec_bundle.next_cells.len() == obj_versions.len()
        &&& forall|i: int|
            #![trigger self.authority_handles@[i].constant()]
            #![trigger self.exec_bundle.prior_cells[i].slot()]
            #![trigger self.exec_bundle.next_cells[i].slot()]
            0 <= i < obj_versions.len() ==> {
                &&& self.authority_handles@[i].constant().0 == obj_versions[i].0
                &&& self.exec_bundle.prior_cells[i].slot() == prior_slot_seq(obj_versions)[i]
                &&& self.exec_bundle.prior_cells[i].auth_id()
                    == self.authority_handles@[i].constant().1
                &&& self.exec_bundle.next_cells[i].slot() == next_slot_seq(obj_versions)[i]
                &&& self.exec_bundle.next_cells[i].auth_id()
                    == self.authority_handles@[i].constant().1
            }
        &&& self.exec_bundle.prior_take_caps@.len() == self.exec_bundle.prior_cells.len()
        &&& forall|i: int|
            #![auto]
            0 <= i < self.exec_bundle.prior_cells.len()
                ==> self.exec_bundle.prior_cells[i].accepts_input(
                self.exec_bundle.prior_take_caps@[i],
                self.exec_bundle.initial_permits@,
            )
        &&& self.exec_bundle.next_publish_caps@.len() == self.exec_bundle.next_cells.len()
        &&& forall|i: int|
            #![trigger self.exec_bundle.next_publish_caps@[i].instance_id()]
            0 <= i < self.exec_bundle.next_cells.len()
                ==> self.exec_bundle.next_publish_caps@[i].instance_id()
                == self.exec_bundle.next_cells[i].inst_id()
    }
}

/// The spawn precondition shared by all spawn functions, apart from the runtime's `wf`.
pub open spec fn spawn_requires(
    st: VdcState,
    task_id: TaskId,
    obj_versions: Seq<(ObjId, SeqNum)>,
) -> bool {
    &&& !st.is_closed()
    &&& st.allocated_task_ids().contains(task_id)
    &&& !log_task_ids(st.log()).contains(task_id)
    &&& obj_versions_match_registered_view(st.registered(), obj_versions)
    &&& forall|obj: ObjId|
        #![auto]
        obj_versions_access_set(obj_versions).contains(obj) && st.registered().contains_key(obj)
            ==> st.registered()[obj].value < MAX_VERSION
    // Each accessed object has a setup authority.
    &&& forall|obj: ObjId|
        #![auto]
        obj_versions_access_set(obj_versions).contains(obj) ==> st.auth_ids().contains_key(obj)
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
    &&& store.values_at(auth_ids, advance_head(versions, versions.dom())) == apply_writes(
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
            obj_versions_access_set(obj_versions).contains(obj) ==> authority_handles.contains_key(
                obj,
            ),
{
    Seq::new(obj_versions.len(), |i: int| authority_handles[obj_versions[i].0])
}

/// Each successor cell matches its dependency slot and object authority.
pub(crate) open spec fn cells_align_with_slots_and_auth(
    cells: Seq<Arc<AuthorityCell>>,
    slots: Seq<(ObjId, SeqNum)>,
    auth_ids: IMap<ObjId, AuthorityId>,
) -> bool {
    &&& cells.len() == slots.len()
    &&& forall|i: int|
        #![trigger cells[i].slot()]
        0 <= i < cells.len() ==> cells[i].slot() == slots[i] && auth_ids.contains_key(slots[i].0)
            && cells[i].auth_id() == auth_ids[slots[i].0]
}

/// Each initial or predecessor cell matches its dependency slot and object authority.
pub(crate) open spec fn prior_cells_align_with_slots_and_auth(
    cells: Seq<PriorCell>,
    slots: Seq<(ObjId, SeqNum)>,
    auth_ids: IMap<ObjId, AuthorityId>,
) -> bool {
    &&& cells.len() == slots.len()
    &&& forall|i: int|
        #![trigger cells[i].slot()]
        0 <= i < cells.len() ==> cells[i].slot() == slots[i] && auth_ids.contains_key(slots[i].0)
            && cells[i].auth_id() == auth_ids[slots[i].0]
}

} // verus!
