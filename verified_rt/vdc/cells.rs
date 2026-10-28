//! Verified handoff registration and terminal consumer claims.
use std::sync::Arc;
use std::vec::Vec;

use super::controller::Vdc;
use super::history::VdcState;
use super::proof::{lemma_access_set_push, lemma_registered_match_entry_at_or_after_initial};
use super::spec::{
    obj_versions_access_set, obj_versions_match_registered_view,
    registered_view_after_verified_rt_registration_fn,
};
use super::task_spec::TaskSpec;
use crate::framework::permissions::Permit;
use crate::framework::types::*;
use crate::verified_rt::authority_cell::{
    cell_ids, lemma_cell_ids_push, AuthorityCell, PriorCell, PriorToken,
};
use crate::verified_rt::authority_protocol::AuthorityProtocol;
use vstd::imap::IMap;
use vstd::iset::ISet;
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
pub(crate) struct VerifiedRtExecHandleBundle {
    pub prior_cells: Vec<PriorCell>,
    pub next_cells: Vec<Arc<AuthorityCell>>,
    pub prior_take_caps: Tracked<Seq<Option<AuthorityProtocol::take_cap>>>,
    pub initial_permits: Tracked<IMap<ObjId, Permit>>,
    pub next_publish_caps: Tracked<Seq<AuthorityProtocol::publish_cap>>,
}

impl VerifiedRtExecHandleBundle {
    /// Positional agreement between task inputs, cells, and their owned capabilities.
    /// `ids` holds the recorded cell of each slot.
    pub(super) open spec fn matches(
        &self,
        inputs: Seq<ObjKey>,
        auth_ids: IMap<ObjId, AuthorityId>,
        ids: IMap<ObjKey, InstanceId>,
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
                &&& (self.prior_cells[i] is Initial <==> inputs[i].1.value == INITIAL_VERSION)
                &&& match self.prior_take_caps@[i] {
                    Some(cap) => self.prior_cells[i].accepts(PriorToken::Predecessor(cap)),
                    None => self.prior_cells[i] is Initial,
                }
                // Each predecessor is the recorded cell for its slot.
                &&& self.prior_cells[i] is Predecessor ==> ids.contains_key(inputs[i])
                    && self.prior_cells[i]->Predecessor_0.inst_id() == ids[inputs[i]]
                &&& self.next_cells[i].slot() == (inputs[i].0, inputs[i].1.next_spec())
                &&& self.next_cells[i].auth_id() == auth_ids[inputs[i].0]
                &&& self.next_publish_caps@[i].instance_id() == self.next_cells[i].inst_id()
            }
    }
}

impl Vdc {
    /// Claim each predecessor and create its successor, in task-input order.
    ///
    /// Each iteration transfers one predecessor capability and retains the successor's capability.
    pub(super) fn claim_task_cells(
        &mut self,
        task_spec: &TaskSpec,
        Tracked(state): Tracked<&VdcState>,
    ) -> (result: VerifiedRtExecHandleBundle)
        requires
            old(self).cells_match(*state),
            state.wf(),
            !state.is_closed(),
            obj_versions_match_registered_view(state.registered(), task_spec.view()),
            forall|obj: ObjId|
                #![auto]
                obj_versions_access_set(task_spec.view()).contains(obj)
                    ==> state.auth_ids().contains_key(obj),
        ensures
            self.pending_matches(
                registered_view_after_verified_rt_registration_fn(
                    state.registered(),
                    task_spec.view(),
                ),
                state.auth_ids(),
                ISet::empty(),
                state.cells().union_prefer_right(cell_ids(result.next_cells@)),
            ),
            self.next_id() == old(self).next_id(),
            result.matches(task_spec.view(), state.auth_ids(), state.cells()),
    {
        proof {
            use_type_invariant(task_spec);
        }
        let ghost auth_ids = state.auth_ids();
        let ghost versions = state.registered();
        let ghost next_id = self.next_id();
        let inputs = task_spec.as_vec();
        let mut bundle = VerifiedRtExecHandleBundle {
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
                !state.is_closed(),
                versions == state.registered(),
                auth_ids == state.auth_ids(),
                obj_versions_match_registered_view(versions, inputs@),
                forall|obj: ObjId|
                    #![auto]
                    obj_versions_access_set(inputs@).contains(obj) ==> auth_ids.contains_key(obj),
                self.next_id() == next_id,
                bundle.matches(inputs@.take(i as int), auth_ids, state.cells()),
                self.pending_matches(
                    registered_view_after_verified_rt_registration_fn(
                        versions,
                        inputs@.take(i as int),
                    ),
                    auth_ids,
                    ISet::empty(),
                    state.cells().union_prefer_right(cell_ids(bundle.next_cells@)),
                ),
            decreases inputs.len() - i,
        {
            let (obj, version) = inputs[i];
            let ghost prefix = inputs@.take(i as int);
            proof {
                lemma_registered_match_entry_at_or_after_initial(versions, inputs@, i as int);
                let current = registered_view_after_verified_rt_registration_fn(versions, prefix);
                assert(current.contains_key(obj) == versions.contains_key(obj));
                assert(self.pending().contains_key(obj) == versions.contains_key(obj));
                if versions.contains_key(obj) {
                    assert(current[obj] == versions[obj]);
                    assert(self.pending()[obj].slot() == (obj, version));
                }
            }
            if version.value == INITIAL_VERSION {
                bundle.prior_cells.push(PriorCell::Initial(Ghost((obj, auth_ids[obj]))));
                proof {
                    bundle.prior_take_caps.borrow_mut().tracked_push(None);
                }
            } else {
                let AuthorityCellEntry { cell, take_cap: Tracked(cap) } = self.claim_consumer(
                    (obj, version),
                );
                bundle.prior_cells.push(PriorCell::Predecessor(cell));
                proof {
                    bundle.prior_take_caps.borrow_mut().tracked_push(Some(cap));
                }
            }
            let successor = (obj, version.next_exec());
            let ghost earlier = bundle.next_cells@;
            let (cell, Tracked(publish_cap)) = self.create_successor(
                successor,
                Ghost(auth_ids[obj]),
            );
            bundle.next_cells.push(cell);
            proof {
                // Earlier successors belong to other objects, so this slot is new.
                lemma_cell_ids_push(earlier, cell);
                bundle.next_publish_caps.borrow_mut().tracked_push(publish_cap);
                assert(inputs@.take(i + 1) == prefix.push((obj, version)));
                lemma_access_set_push(prefix, (obj, version));
            }
            i += 1;
        }
        assert(inputs@.take(inputs.len() as int) == inputs@);
        bundle
    }

    /// Consume a terminal slot once, after registration is closed.
    ///
    /// Registry agreement proves the final slot exists and belongs to this authority.
    pub fn take_terminal_cell(
        &mut self,
        obj_id: ObjId,
        seq_num: SeqNum,
        Ghost(auth_ids): Ghost<IMap<ObjId, AuthorityId>>,
        Tracked(state): Tracked<&mut VdcState>,
    ) -> (result: (Arc<AuthorityCell>, Tracked<AuthorityProtocol::take_cap>))
        requires
            old(self).cells_match(*old(state)),
            old(state).wf(),
            old(state).is_closed(),
            !old(state).claimed_terminal_objects().contains(obj_id),
            old(state).registered().contains_key(obj_id),
            old(state).registered()[obj_id] == seq_num,
            auth_ids.contains_key(obj_id),
            old(state).auth_ids().contains_key(obj_id),
            old(state).auth_ids()[obj_id] == auth_ids[obj_id],
        ensures
            self.cells_match(*state),
            self.next_id() == old(self).next_id(),
            state.wf(),
            state.is_closed(),
            state.registered() == old(state).registered(),
            state.log() == old(state).log(),
            state.allocated_task_ids() == old(state).allocated_task_ids(),
            state.completed() == old(state).completed(),
            state.auth_ids() == old(state).auth_ids(),
            state.claimed_terminal_objects() == old(state).claimed_terminal_objects().insert(
                obj_id,
            ),
            result.0.slot() == (obj_id, seq_num),
            result.0.auth_id() == auth_ids[obj_id],
            result.0.inst_id() == old(state).cells()[(obj_id, seq_num)],
            result.1@.instance_id() == result.0.inst_id(),
            state.cells() == old(state).cells(),
            state.receipt_slots() == old(state).receipt_slots(),
    {
        assert(self.pending().contains_key(obj_id));
        let AuthorityCellEntry { cell, take_cap } = self.claim_consumer((obj_id, seq_num));
        proof {
            state.claim_terminal(obj_id);
        }
        (cell, take_cap)
    }
}

} // verus!
