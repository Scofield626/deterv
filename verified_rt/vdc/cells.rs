//! Verified task registration: handoff cells, history, and initial permits.
use std::sync::Arc;
use std::vec::Vec;

use super::controller::{VTaskId, Vdc};
use super::proof::{lemma_access_set_push, lemma_registered_entry};
use super::spec::{
    obj_versions_match_registered_view, registered_after, registered_task, spawn_requires, VdcState,
};
use super::task_spec::TaskSpec;
use crate::framework::permissions::Permit;
use crate::framework::store::objs_of;
use crate::framework::types::*;
use crate::verified_rt::authority_cell::{cell_ids, lemma_cell_ids_push, AuthorityCell, PriorCell};
use crate::verified_rt::authority_protocol::AuthorityProtocol;
use vstd::imap::IMap;
use vstd::prelude::*;
use vstd::seq::Seq;

verus! {

/// The cell and its sole unclaimed take capability.
pub(super) struct AuthorityCellEntry {
    pub(super) cell: Arc<AuthorityCell>,
    pub(super) take_cap: Tracked<AuthorityProtocol::take_cap>,
}

impl AuthorityCellEntry {
    #[verifier::type_invariant]
    pub(super) open spec fn wf(&self) -> bool {
        self.take_cap@.instance_id() == self.cell.inst_id() && self.take_cap@.value()
    }
}

/// Prior and successor cells with their matching authority-protocol capabilities.
pub(crate) struct TaskCells {
    pub prior_cells: Vec<PriorCell>,
    pub next_cells: Vec<Arc<AuthorityCell>>,
    pub prior_take_caps: Tracked<Seq<Option<AuthorityProtocol::take_cap>>>,
    pub initial_permits: Tracked<IMap<ObjId, Permit>>,
    pub next_publish_caps: Tracked<Seq<AuthorityProtocol::publish_cap>>,
}

impl TaskCells {
    /// Positional agreement between task inputs, cells, and their owned capabilities.
    /// `ids` holds the recorded cell of each slot, and every cell belongs to store instance
    /// `instance_id`.
    pub(crate) open spec fn matches(
        &self,
        inputs: Seq<ObjKey>,
        auth_ids: IMap<ObjId, AuthorityId>,
        ids: IMap<ObjKey, InstanceId>,
        instance_id: int,
    ) -> bool {
        &&& self.prior_cells.len() == inputs.len()
        &&& self.next_cells.len() == inputs.len()
        &&& self.prior_take_caps@.len() == inputs.len()
        &&& self.next_publish_caps@.len() == inputs.len()
        &&& forall|i: int|
            #![trigger self.prior_cells[i]]
            #![trigger self.next_cells[i]]
            0 <= i < inputs.len() ==> {
                &&& self.prior_cells[i].slot() == inputs[i]
                &&& self.prior_cells[i].auth_id() == auth_ids[inputs[i].0]
                &&& (self.prior_cells[i] is Initial <==> inputs[i].1.value
                    == INITIAL_VERSION)
                // Each predecessor is the recorded cell for its slot, with its take capability.
                &&& self.prior_cells[i] is Predecessor ==> ids.contains_key(inputs[i])
                    && self.prior_cells[i]->Predecessor_0.inst_id() == ids[inputs[i]]
                    && self.prior_cells[i].accepts_input(
                    self.prior_take_caps@[i],
                    self.initial_permits@,
                    instance_id,
                )
                &&& self.next_cells[i].slot() == (inputs[i].0, inputs[i].1.next_spec())
                &&& self.next_cells[i].auth_id() == auth_ids[inputs[i].0]
                &&& self.next_cells[i].instance_id() == instance_id
                &&& self.next_publish_caps@[i].instance_id() == self.next_cells[i].inst_id()
            }
    }
}

impl Vdc {
    /// Register the task: claim each predecessor and create its successor in store instance
    /// `instance_id`, in task-input order, then record the task and hand over the initial permits
    /// of the objects it registers first.
    pub(crate) fn register_task(
        &mut self,
        task: VTaskId,
        task_spec: &TaskSpec,
        Tracked(state): Tracked<&mut VdcState>,
        instance_id: Ghost<int>,
    ) -> (result: TaskCells)
        requires
            old(self).cells_match(*old(state), instance_id@),
            old(state).wf(),
            spawn_requires(*old(state), task.id(), task_spec.view()),
        ensures
            self.cells_match(*state, instance_id@),
            self.next_id() == old(self).next_id(),
            registered_task(*old(state), *state, task.id(), task_spec.view()),
            result.matches(
                task_spec.view(),
                old(state).auth_ids(),
                old(state).cells(),
                instance_id@,
            ),
            forall|i: int|
                #![trigger result.prior_cells[i]]
                0 <= i < result.prior_cells.len() ==> result.prior_cells[i].accepts_input(
                    result.prior_take_caps@[i],
                    result.initial_permits@,
                    instance_id@,
                ),
            state.registered_outputs(task.id(), cell_ids(result.next_cells@)),
    {
        proof {
            use_type_invariant(task_spec);
        }
        let ghost auth_ids = state.auth_ids();
        let ghost versions = state.registered();
        let ghost next_id = self.next_id();
        let inputs = task_spec.as_vec();
        let mut cells = TaskCells {
            prior_cells: Vec::new(),
            next_cells: Vec::with_capacity(inputs.len()),
            prior_take_caps: Tracked(Seq::tracked_empty()),
            initial_permits: Tracked(IMap::tracked_empty()),
            next_publish_caps: Tracked(Seq::tracked_empty()),
        };
        let mut i = 0usize;
        while i < inputs.len()
            invariant
                i <= inputs.len(),
                inputs@ == task_spec.view(),
                task_spec.well_formed(),
                state.wf(),
                versions == state.registered(),
                auth_ids == state.auth_ids(),
                obj_versions_match_registered_view(versions, inputs@),
                forall|obj: ObjId|
                    #![auto]
                    objs_of(inputs@).contains(obj) ==> auth_ids.contains_key(obj),
                self.next_id() == next_id,
                cells.matches(inputs@.take(i as int), auth_ids, state.cells(), instance_id@),
                self.pending_matches(
                    registered_after(versions, inputs@.take(i as int)),
                    auth_ids,
                    state.cells().union_prefer_right(cell_ids(cells.next_cells@)),
                    instance_id@,
                ),
            decreases inputs.len() - i,
        {
            let (obj, version) = inputs[i];
            let ghost prefix = inputs@.take(i as int);
            proof {
                lemma_registered_entry(versions, inputs@, i as int);
                assert(self.pending().contains_key(obj) == versions.contains_key(obj));
            }
            if version.value == INITIAL_VERSION {
                cells.prior_cells.push(PriorCell::Initial(Ghost((obj, auth_ids[obj]))));
                proof {
                    cells.prior_take_caps.borrow_mut().tracked_push(None);
                }
            } else {
                let AuthorityCellEntry { cell, take_cap: Tracked(cap) } = self.claim_consumer(
                    (obj, version),
                );
                cells.prior_cells.push(PriorCell::Predecessor(cell));
                proof {
                    cells.prior_take_caps.borrow_mut().tracked_push(Some(cap));
                }
            }
            let successor = (obj, version.next_exec());
            let ghost earlier = cells.next_cells@;
            let (cell, Tracked(publish_cap)) = self.create_successor(
                successor,
                Ghost(auth_ids[obj]),
                instance_id,
            );
            cells.next_cells.push(cell);
            proof {
                // Earlier successors belong to other objects, so this slot is new.
                lemma_cell_ids_push(earlier, cell);
                cells.next_publish_caps.borrow_mut().tracked_push(publish_cap);
                assert(inputs@.take(i + 1) == prefix.push((obj, version)));
                lemma_access_set_push(prefix, (obj, version));
            }
            i += 1;
        }
        assert(inputs@.take(inputs.len() as int) == inputs@);
        let tracked initial;
        proof {
            initial = state.record_registration(task.id(), task_spec.view(), cells.next_cells@);
            assert forall|i: int|
                #![trigger cells.prior_cells[i]]
                0 <= i < cells.prior_cells.len() implies cells.prior_cells[i].accepts_input(
                cells.prior_take_caps@[i],
                initial,
                instance_id@,
            ) by {
                lemma_registered_entry(versions, task_spec.view(), i);
                if cells.prior_cells[i] is Initial {
                    assert(initial.contains_key(cells.prior_cells[i].slot().0));
                }
            }
        }
        cells.initial_permits = Tracked(initial);
        cells
    }
}

} // verus!
