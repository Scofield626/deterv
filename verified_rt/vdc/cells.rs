//! Trusted cell-map operations and distribution of authority-protocol capabilities.
use std::sync::Arc;
use std::vec::Vec;

use super::controller::{VTaskId, Vdc};
use super::history::VdcState;
use super::registration::{
    next_slot_seq, obj_versions_access_set, prior_slot_seq, registered_version_from_view,
    unique_obj_ids,
};
use crate::framework::permissions::Permit;
use crate::framework::types::*;
use crate::verified_rt::authority_cell::{AuthorityCell, PriorCell, PriorToken};
use crate::verified_rt::authority_protocol::AuthorityProtocol;
use vstd::imap::IMap;
use vstd::prelude::*;
use vstd::seq::Seq;

verus! {

/// An authority cell and the capabilities not yet claimed by tasks.
pub(super) struct AuthorityCellEntry {
    cell: Arc<AuthorityCell>,
    publish_cap: Option<Tracked<AuthorityProtocol::publish_cap>>,
    /// Claimed with `publish_cap` by the task that will publish this cell.
    phase: Option<Tracked<AuthorityProtocol::phase>>,
    take_cap: Option<Tracked<AuthorityProtocol::take_cap>>,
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
    /// Look up prior and successor cells and claim their one-shot capabilities.
    ///
    /// Trusted boundary: DashMap bookkeeping must preserve the cell/capability instance IDs.
    /// Each input version equals the object's registered version, so no earlier registration
    /// has claimed this prior take capability or this successor publish capability.
    /// The `expect` calls guard that invariant at runtime.
    #[verifier::external_body]
    pub(super) fn register_handles_primitive(
        &self,
        task: VTaskId,
        obj_versions: &Vec<(ObjId, SeqNum)>,
        Ghost(auth_ids): Ghost<IMap<ObjId, AuthorityId>>,
        Tracked(state): Tracked<&VdcState>,
    ) -> (result: (
        Vec<PriorCell>,
        Vec<Arc<AuthorityCell>>,
        Tracked<Seq<Option<AuthorityProtocol::take_cap>>>,
        Tracked<Seq<AuthorityProtocol::publish_cap>>,
        Tracked<Seq<AuthorityProtocol::phase>>,
    ))
        requires
            state.wf(),
            !state.is_closed(),
            state.allocated_task_ids().contains(task.id()),
            forall|obj: ObjId|
                #![auto]
                obj_versions_access_set(obj_versions@).contains(obj)
                    ==> state.auth_ids().contains_key(obj) && state.auth_ids()[obj]
                    == auth_ids[obj],
            unique_obj_ids(obj_versions@),
            forall|obj: ObjId|
                #![auto]
                obj_versions_access_set(obj_versions@).contains(obj) ==> auth_ids.contains_key(obj),
            forall|i: int|
                #![auto]
                0 <= i < obj_versions@.len() ==> obj_versions@[i].1.value < MAX_VERSION,
            // Matching the registered version ensures these capabilities remain unclaimed.
            forall|i: int|
                #![auto]
                0 <= i < obj_versions@.len() ==> obj_versions@[i].1 == registered_version_from_view(
                    state.registered(),
                    obj_versions@[i].0,
                ),
            forall|obj: ObjId|
                #![auto]
                state.registered().contains_key(obj) ==> state.registered()[obj].value
                    >= INITIAL_VERSION,
        ensures
    // Prior cells

            result.0.len() == prior_slot_seq(obj_versions@).len(),
            forall|i: int|
                #![trigger result.0[i]]
                0 <= i < result.0.len() ==> (result.0[i] is Initial <==> obj_versions@[i].1.value
                    == INITIAL_VERSION),
            forall|i: int|
                #![auto]
                0 <= i < result.0.len() ==> result.0[i].slot() == prior_slot_seq(obj_versions@)[i],
            forall|i: int|
                #![auto]
                0 <= i < result.0.len() ==> result.0[i].auth_id() == auth_ids[prior_slot_seq(
                    obj_versions@,
                )[i].0],
            // Next cells
            result.1.len() == next_slot_seq(obj_versions@).len(),
            forall|i: int|
                #![auto]
                0 <= i < result.1.len() ==> result.1[i].slot() == next_slot_seq(obj_versions@)[i],
            forall|i: int|
                #![auto]
                0 <= i < result.1.len() ==> result.1[i].auth_id() == auth_ids[next_slot_seq(
                    obj_versions@,
                )[i].0],
            // Take caps linked to prior cells
            result.2@.len() == result.0.len(),
            forall|i: int|
                #![trigger result.0[i]]
                0 <= i < result.0.len() ==> match result.2@[i] {
                    Some(cap) => result.0[i].accepts(PriorToken::Predecessor(cap)),
                    None => result.0[i] is Initial,
                },
            // Publish caps linked to next cells
            result.3@.len() == result.1.len(),
            forall|i: int|
                #![auto]
                0 <= i < result.1.len() ==> result.3@[i].instance_id() == result.1[i].inst_id(),
            // Phase tokens linked to next cells, each still Pending (not yet published).
            result.4@.len() == result.1.len(),
            forall|i: int|
                #![auto]
                0 <= i < result.1.len() ==> result.4@[i].instance_id() == result.1[i].inst_id()
                    && result.4@[i].value() is Pending,
    {
        let _ = task;
        let mut prior_cells: Vec<PriorCell> = Vec::new();
        let mut next_cells: Vec<Arc<AuthorityCell>> = Vec::with_capacity(obj_versions.len());
        let tracked mut prior_take_caps = Seq::<
            Option<AuthorityProtocol::take_cap>,
        >::tracked_empty();
        let tracked mut next_publish_caps = Seq::<AuthorityProtocol::publish_cap>::tracked_empty();
        let tracked mut next_phases = Seq::<AuthorityProtocol::phase>::tracked_empty();

        for (obj_id, seq_num) in obj_versions {
            // Prior and successor keys can hash to the same DashMap shard.
            // Release the prior write guard before locking the successor to prevent a deadlock.
            // Initial ownership comes directly from the coordinator's tracked state.
            if seq_num.value == INITIAL_VERSION {
                prior_cells.push(PriorCell::Initial(Ghost((*obj_id, auth_ids[*obj_id]))));
                proof {
                    prior_take_caps.tracked_push(None);
                }
            } else {
                let mut prior_entry = self.map.entry((*obj_id, *seq_num)).or_insert_with(
                    ||
                        {
                            let (cell, pub_cap, phase, take_cap) = AuthorityCell::new(
                                *obj_id,
                                *seq_num,
                                Ghost(auth_ids[*obj_id]),
                            );
                            AuthorityCellEntry {
                                cell: Arc::new(cell),
                                publish_cap: Some(pub_cap),
                                phase: Some(phase),
                                take_cap: Some(take_cap),
                            }
                        },
                );
                prior_cells.push(PriorCell::Predecessor(prior_entry.cell.clone()));
                let taken_take_cap = prior_entry.take_cap.take().expect(
                    "take_cap missing: violates cap-availability precondition \
                     (registered_version_from_view == obj_versions[i].1)",
                );
                proof {
                    let Tracked(take_cap) = taken_take_cap;
                    prior_take_caps.tracked_push(Some(take_cap));
                }
            }

            let next_seq = SeqNum { value: seq_num.value + 1 };
            {
                let mut next_entry = self.map.entry((*obj_id, next_seq)).or_insert_with(
                    ||
                        {
                            let (cell, pub_cap, phase, take_cap) = AuthorityCell::new(
                                *obj_id,
                                next_seq,
                                Ghost(auth_ids[*obj_id]),
                            );
                            AuthorityCellEntry {
                                cell: Arc::new(cell),
                                publish_cap: Some(pub_cap),
                                phase: Some(phase),
                                take_cap: Some(take_cap),
                            }
                        },
                );
                next_cells.push(next_entry.cell.clone());
                let taken_pub_cap = next_entry.publish_cap.take().expect(
                    "publish_cap missing: violates cap-availability precondition \
                     (registered_version_from_view == obj_versions[i].1)",
                );
                let taken_phase = next_entry.phase.take().expect(
                    "phase missing: violates cap-availability precondition \
                     (registered_version_from_view == obj_versions[i].1)",
                );
                proof {
                    let Tracked(pub_cap) = taken_pub_cap;
                    next_publish_caps.tracked_push(pub_cap);
                    let Tracked(phase) = taken_phase;
                    next_phases.tracked_push(phase);
                }
            }
        }

        (
            prior_cells,
            next_cells,
            Tracked(prior_take_caps),
            Tracked(next_publish_caps),
            Tracked(next_phases),
        )
    }

    /// Consume a terminal slot once, after registration is closed.
    ///
    /// Trusted DashMap retrieval: the exclusive history guarantees that the
    /// slot exists, belongs to this authority, and has not been claimed.
    #[verifier::external_body]
    pub fn take_terminal_cell(
        &self,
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
        let mut entry = self.map.get_mut(&(obj_id, seq_num)).expect(
            "terminal cell missing: terminal collection ran before the object's last registration",
        );
        let cell = entry.cell.clone();
        let take_cap = entry.take_cap.take().expect("terminal take_cap already claimed");
        drop(entry);
        (cell, take_cap)
    }

    /// Cleanup requires ownership of each cell's exact object/version authority.
    /// Remove only the exact cell whose input permission the worker acquired.
    #[verifier::external_body]
    pub(crate) fn remove_prior(
        &self,
        obj_versions: &Vec<(ObjId, SeqNum)>,
        cells: &Vec<PriorCell>,
        Tracked(permits): Tracked<&Seq<Permit>>,
    )
        requires
            obj_versions.len() == cells.len(),
            cells.len() == permits.len(),
            forall|i: int|
                #![auto]
                0 <= i < cells.len() ==> cells@[i].slot() == obj_versions@[i] && permits[i].wf()
                    && permits[i].obj == obj_versions@[i].0 && permits[i].version()
                    == obj_versions@[i].1 && permits[i].auth_id == cells@[i].auth_id(),
    {
        for ((obj_id, seq_num), cell) in obj_versions.iter().zip(cells.iter()) {
            if let PriorCell::Predecessor(cell) = cell {
                self.map.remove_if(&(*obj_id, *seq_num), |_, entry| Arc::ptr_eq(&entry.cell, cell));
            }
        }
    }
}

} // verus!
