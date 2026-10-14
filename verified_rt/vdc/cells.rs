//! Trusted cell-map operations and distribution of authority-protocol capabilities.
use std::sync::Arc;
use std::vec::Vec;

use super::controller::{VTaskId, Vdc};
use super::history::VdcState;
use super::registration::{
    next_slot_seq, obj_versions_access_set, obj_versions_match_registered_view, prior_slot_seq,
    TaskSpec,
};
use crate::framework::permissions::Permit;
use crate::framework::types::*;
use crate::verified_rt::authority_cell::{AuthorityCell, PriorCell, PriorToken};
use crate::verified_rt::authority_protocol::AuthorityProtocol;
use vstd::imap::IMap;
use vstd::prelude::*;
use vstd::seq::Seq;

verus! {

/// The cell and its sole unclaimed take capability.
pub(super) struct AuthorityCellEntry {
    cell: Arc<AuthorityCell>,
    take_cap: Tracked<AuthorityProtocol::take_cap>,
}

/// Prior and successor cells with their matching authority-protocol capabilities.
pub(crate) struct VerifiedRtExecHandleBundle {
    pub prior_cells: Vec<PriorCell>,
    pub next_cells: Vec<Arc<AuthorityCell>>,
    pub prior_take_caps: Tracked<Seq<Option<AuthorityProtocol::take_cap>>>,
    pub initial_permits: Tracked<IMap<ObjId, Permit>>,
    pub next_publish_caps: Tracked<Seq<AuthorityProtocol::publish_cap>>,
    /// Phase tokens in successor-cell order, paired with `next_publish_caps`.
    /// Publication changes each phase from Pending to Ready and sends it through the cell's `GhostOneShot`.
    pub next_phases: Tracked<Seq<AuthorityProtocol::phase>>,
}

impl Vdc {
    /// Remove the map entry when its sole consumer claims it.
    /// The publisher and consumer keep the cell alive through their own `Arc`s.
    /// Only the trusted registration and terminal-claim operations call this helper.
    #[verifier::external_body]
    fn claim_consumer(&mut self, slot: ObjKey) -> AuthorityCellEntry {
        self.map.remove(&slot.0.id).expect("cell missing or already claimed")
    }

    /// Create a successor and retain only the future consumer's take capability.
    /// Registration guarantees this object/version slot has not been created before.
    #[verifier::external_body]
    fn create_successor(&mut self, slot: ObjKey, auth_id: Ghost<AuthorityId>) -> (
        Arc<AuthorityCell>,
        Tracked<AuthorityProtocol::publish_cap>,
        Tracked<AuthorityProtocol::phase>,
    ) {
        let (cell, publish_cap, phase, take_cap) = AuthorityCell::new(slot.0, slot.1, auth_id);
        let cell = Arc::new(cell);
        let previous = self.map.insert(
            slot.0.id,
            AuthorityCellEntry { cell: cell.clone(), take_cap },
        );
        assert!(previous.is_none(), "successor cell already registered");
        (cell, publish_cap, phase)
    }

    /// Claim each predecessor and create its successor, in task-input order.
    ///
    /// Trusted map operations preserve cell/capability identity and claim each entry once.
    /// The consumed task token and matching registered versions prevent repeated claims.
    #[verifier::external_body]
    pub(super) fn claim_task_cells(
        &mut self,
        task: VTaskId,
        task_spec: &TaskSpec,
        Tracked(state): Tracked<&VdcState>,
    ) -> (result: VerifiedRtExecHandleBundle)
        requires
            state.wf(),
            !state.is_closed(),
            state.allocated_task_ids().contains(task.id()),
            obj_versions_match_registered_view(state.registered(), task_spec.view()),
            forall|obj: ObjId|
                #![auto]
                obj_versions_access_set(task_spec.view()).contains(obj)
                    ==> state.auth_ids().contains_key(obj),
        ensures
            self.next_id() == old(self).next_id(),
            result.prior_cells.len() == task_spec.view().len(),
            result.next_cells.len() == task_spec.view().len(),
            result.prior_take_caps@.len() == task_spec.view().len(),
            result.next_publish_caps@.len() == task_spec.view().len(),
            result.next_phases@.len() == task_spec.view().len(),
            forall|i: int|
                #![trigger result.prior_cells[i]]
                0 <= i < task_spec.view().len() ==> {
                    &&& result.prior_cells[i].slot() == prior_slot_seq(task_spec.view())[i]
                    &&& result.prior_cells[i].auth_id() == state.auth_ids()[task_spec.view()[i].0]
                    &&& (result.prior_cells[i] is Initial <==> task_spec.view()[i].1.value
                        == INITIAL_VERSION)
                    &&& match result.prior_take_caps@[i] {
                        Some(cap) => result.prior_cells[i].accepts(PriorToken::Predecessor(cap)),
                        None => result.prior_cells[i] is Initial,
                    }
                },
            forall|i: int|
                #![trigger result.next_cells[i]]
                0 <= i < task_spec.view().len() ==> {
                    &&& result.next_cells[i].slot() == next_slot_seq(task_spec.view())[i]
                    &&& result.next_cells[i].auth_id() == state.auth_ids()[task_spec.view()[i].0]
                },
            forall|i: int|
                #![trigger result.next_publish_caps@[i].instance_id()]
                0 <= i < result.next_cells.len() ==> result.next_publish_caps@[i].instance_id()
                    == result.next_cells[i].inst_id(),
            forall|i: int|
                #![trigger result.next_phases@[i].instance_id()]
                #![trigger result.next_phases@[i].value()]
                0 <= i < result.next_cells.len() ==> result.next_phases@[i].instance_id()
                    == result.next_cells[i].inst_id() && result.next_phases@[i].value() is Pending,
    {
        let _ = task;
        let ghost auth_ids = state.auth_ids();
        let mut prior_cells = Vec::new();
        let mut next_cells = Vec::with_capacity(task_spec.as_vec().len());
        let tracked mut prior_take_caps = Seq::tracked_empty();
        let tracked mut next_publish_caps = Seq::tracked_empty();
        let tracked mut next_phases = Seq::tracked_empty();

        for &(obj, version) in task_spec.as_vec() {
            if version.value == INITIAL_VERSION {
                prior_cells.push(PriorCell::Initial(Ghost((obj, auth_ids[obj]))));
                proof {
                    prior_take_caps.tracked_push(None);
                }
            } else {
                let AuthorityCellEntry { cell, take_cap: Tracked(cap) } = self.claim_consumer(
                    (obj, version),
                );
                prior_cells.push(PriorCell::Predecessor(cell));
                proof {
                    prior_take_caps.tracked_push(Some(cap));
                }
            }
            let successor = (obj, SeqNum { value: version.value + 1 });
            let (cell, Tracked(publish_cap), Tracked(phase)) = self.create_successor(
                successor,
                Ghost(auth_ids[obj]),
            );
            next_cells.push(cell);
            proof {
                next_publish_caps.tracked_push(publish_cap);
                next_phases.tracked_push(phase);
            }
        }
        VerifiedRtExecHandleBundle {
            prior_cells,
            next_cells,
            prior_take_caps: Tracked(prior_take_caps),
            initial_permits: Tracked(IMap::tracked_empty()),
            next_publish_caps: Tracked(next_publish_caps),
            next_phases: Tracked(next_phases),
        }
    }

    /// Consume a terminal slot once, after registration is closed.
    ///
    /// Trusted map retrieval: the exclusive history guarantees that the
    /// slot exists, belongs to this authority, and has not been claimed.
    #[verifier::external_body]
    pub fn take_terminal_cell(
        &mut self,
        obj_id: ObjId,
        seq_num: SeqNum,
        Ghost(auth_ids): Ghost<IMap<ObjId, AuthorityId>>,
        Tracked(state): Tracked<&mut VdcState>,
    ) -> (result: (Arc<AuthorityCell>, Tracked<AuthorityProtocol::take_cap>))
        requires
            old(state).wf(),
            old(state).is_closed(),
            !old(state).claimed_terminal_objects().contains(obj_id),
            old(state).registered().contains_key(obj_id),
            old(state).registered()[obj_id] == seq_num,
            auth_ids.contains_key(obj_id),
            old(state).auth_ids().contains_key(obj_id),
            old(state).auth_ids()[obj_id] == auth_ids[obj_id],
        ensures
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
            result.1@.instance_id() == result.0.inst_id(),
    {
        let AuthorityCellEntry { cell, take_cap } = self.claim_consumer((obj_id, seq_num));
        (cell, take_cap)
    }
}

} // verus!
