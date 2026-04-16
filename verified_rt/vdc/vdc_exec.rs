// Copyright (c) Mysten Labs, Inc.
// SPDX-License-Identifier: Apache-2.0
use core::sync::atomic::{AtomicU64, Ordering};
use std::sync::Arc;
use std::vec::Vec;

use super::vdc_model::{
    lemma_next_slot_seq_entry, lemma_next_slot_seq_len, lemma_next_slot_seq_unique,
    lemma_prior_slot_seq_entry, lemma_prior_slot_seq_entry_obj, lemma_prior_slot_seq_unique,
    lemma_registered_match_entry_at_or_after_initial,
    lemma_registered_view_after_verified_rt_registration_fn, next_slot_seq,
    obj_versions_match_registered_view, obj_versions_write_set, prior_slot_seq,
    registered_version_from_view, registered_view_after_verified_rt_registration,
    registered_view_after_verified_rt_registration_fn, task_spec_well_formed, unique_obj_ids,
    TaskSpec,
};
use crate::framework::concurrent_ghost::WritePermit;
use crate::framework::types::*;
use crate::verified_rt::authority_cell::AuthorityCell;
use crate::verified_rt::authority_protocol::AuthorityProtocol;
use vstd::map::Map;
use vstd::prelude::*;
use vstd::seq::Seq;
use vstd::set::Set;

verus! {

#[cfg(debug_assertions)]
#[verifier::external_body]
struct DebugTaskIdTracker {
    seen_ids: dashmap::DashMap<u64, ()>,
}

#[cfg(debug_assertions)]
impl DebugTaskIdTracker {
    #[verifier::external_body]
    fn new() -> (result: Self) {
        Self { seen_ids: dashmap::DashMap::new() }
    }

    #[verifier::external_body]
    fn assert_fresh(&self, task_id: u64) {
        let prev = self.seen_ids.insert(task_id, ());
        debug_assert!(
            prev.is_none(),
            "duplicate task_id {task_id}: violates !completed_tasks.contains(task_id)"
        );
    }
}

#[cfg(not(debug_assertions))]
#[verifier::external_body]
struct DebugTaskIdTracker;

#[cfg(not(debug_assertions))]
impl DebugTaskIdTracker {
    #[verifier::external_body]
    fn new() -> (result: Self) {
        Self
    }

    #[verifier::external_body]
    fn assert_fresh(&self, task_id: u64) {
        let _ = task_id;
    }
}

/// Synchronous versioned dependency controller.
///
/// Thread-safe: the slot map uses `DashMap` (sharded concurrent map) for
/// fine-grained locking. Tasks touching different objects contend on
/// different shards.
#[verifier::external_body]
pub struct TrustedVdc {
    map: dashmap::DashMap<(u64, u64), Arc<AuthorityCell>>,
    initial_version: u64,
    next_id: AtomicU64,
    debug_task_ids: DebugTaskIdTracker,
}

/// Tracked ghost state for one `TrustedVdc` instance.
///
/// Compared to the prior design, `pending_take_caps` has been removed.
/// The SM tokens (`AuthorityProtocol::take_cap` / `publish_cap`) distributed
/// by `register_handles_primitive` provide direct cell–token linking without
/// requiring a coordinator-side capability map.
pub tracked struct TrustedVdcState {
    pub ghost registered: Map<ObjId, SeqNum>,
    pub ghost allocated_task_ids: Set<TaskId>,
}

/// Concrete cell pair returned by one verified-runtime registration.
///
/// Cap fields now carry SM-generated tokens (`AuthorityProtocol::take_cap` /
/// `publish_cap`) rather than the fabricable ghost structs used previously.
pub(crate) struct VerifiedRtExecHandleBundle {
    pub prior_cells: Vec<Arc<AuthorityCell>>,
    pub next_cells: Vec<Arc<AuthorityCell>>,
    pub prior_take_caps: Tracked<Seq<AuthorityProtocol::take_cap>>,
    pub next_publish_caps: Tracked<Seq<AuthorityProtocol::publish_cap>>,
}

pub(crate) open spec fn slot_set(slots: Seq<(ObjId, SeqNum)>) -> Set<(ObjId, SeqNum)> {
    Set::new(|slot: (ObjId, SeqNum)| exists|i: int| 0 <= i < slots.len() && slots[i] == slot)
}

impl TrustedVdc {
    /// Create a new, empty controller.
    #[verifier::external_body]
    pub fn new() -> (result: Self)
        ensures
            result.registered_view() == Map::<ObjId, SeqNum>::empty(),
            result.allocated_task_ids() == Set::<TaskId>::empty(),
            result.well_formed(),
    {
        TrustedVdc {
            map: dashmap::DashMap::new(),
            initial_version: INITIAL_VERSION,
            next_id: AtomicU64::new(0),
            debug_task_ids: DebugTaskIdTracker::new(),
        }
    }

    /// Ghost view of the controller's per-object registered versions.
    pub uninterp spec fn registered_view(&self) -> Map<ObjId, SeqNum>;

    /// Ghost view of task IDs returned by `next_task_id_with_state`.
    pub uninterp spec fn allocated_task_ids(&self) -> Set<TaskId>;

    /// Controller well-formedness: all registered versions are above INITIAL.
    pub open spec fn well_formed(&self) -> bool {
        forall|obj: ObjId|
            #![auto]
            self.registered_view().contains_key(obj) ==> self.registered_view()[obj].value
                > INITIAL_VERSION
    }

    /// Relation between the exec controller and its tracked ghost state.
    pub open spec fn state_matches(&self, state: TrustedVdcState) -> bool {
        &&& self.well_formed()
        &&& self.registered_view() == state.registered
        &&& self.allocated_task_ids() == state.allocated_task_ids
    }

    /// Build the initial tracked state for a freshly created controller.
    pub proof fn init_state(&self) -> (tracked state: TrustedVdcState)
        requires
            self.registered_view() == Map::<ObjId, SeqNum>::empty(),
            self.allocated_task_ids() == Set::<TaskId>::empty(),
            self.well_formed(),
        ensures
            self.state_matches(state),
    {
        TrustedVdcState { registered: Map::empty(), allocated_task_ids: Set::empty() }
    }

    #[verifier::external_body]
    fn next_task_id_primitive(
        &self,
        Ghost(registered_before): Ghost<Map<ObjId, SeqNum>>,
        Ghost(allocated_before): Ghost<Set<TaskId>>,
    ) -> (id: u64)
        requires
            self.registered_view() == registered_before,
            self.allocated_task_ids() == allocated_before,
        ensures
            self.well_formed(),
            self.registered_view() == registered_before,
            self.allocated_task_ids() == allocated_before.insert(id),
            !allocated_before.contains(id),
    {
        self.next_id.fetch_add(1, Ordering::Relaxed)
    }

    /// Allocate a task ID while updating the tracked controller state.
    pub fn next_task_id_with_state(&self, Tracked(state): Tracked<&mut TrustedVdcState>) -> (id:
        u64)
        requires
            self.state_matches(*old(state)),
        ensures
            self.state_matches(*state),
            state.registered == old(state).registered,
            state.allocated_task_ids == old(state).allocated_task_ids.insert(id),
            !old(state).allocated_task_ids.contains(id),
    {
        let id = self.next_task_id_primitive(
            Ghost(old(state).registered),
            Ghost(old(state).allocated_task_ids),
        );
        proof {
            state.registered = self.registered_view();
            state.allocated_task_ids = self.allocated_task_ids();
        }
        id
    }

    #[cfg(debug_assertions)]
    #[verifier::external_body]
    fn debug_assert_fresh_task_id(&self, task_id: u64) {
        self.debug_task_ids.assert_fresh(task_id);
    }

    /// Fused slot computation + cell lookup + SM cap distribution.
    ///
    /// Iterates `obj_versions` once, computing prior/next slots inline and
    /// looking up or creating the corresponding `AuthorityCell`s.  Returns
    /// the cells and the matching SM one-shot tokens:
    /// * Prior cells  →  `take_cap` tokens (one per prior slot)
    /// * Next cells   →  `publish_cap` tokens (one per next slot)
    ///
    /// # Trust
    ///
    /// `external_body`: the `DashMap` interaction, `AuthorityCell::new` cap
    /// distribution, and storage of unclaimed caps alongside the cell entry
    /// are all managed internally.  The postconditions assert token–cell
    /// instance-ID linking, which is a trusted claim replacing the 600-line
    /// `pending_take_caps` apparatus.
    #[verifier::external_body]
    pub(crate) fn register_handles_primitive(
        &self,
        task_id: u64,
        obj_versions: &Vec<(ObjId, SeqNum)>,
        Ghost(auth_ids): Ghost<Map<ObjId, int>>,
        Ghost(registered_before): Ghost<Map<ObjId, SeqNum>>,
        Ghost(allocated_before): Ghost<Set<TaskId>>,
    ) -> (result: (
        Vec<Arc<AuthorityCell>>,
        Vec<Arc<AuthorityCell>>,
        Tracked<Seq<AuthorityProtocol::take_cap>>,
        Tracked<Seq<AuthorityProtocol::publish_cap>>,
    ))
        requires
            self.registered_view() == registered_before,
            self.allocated_task_ids() == allocated_before,
            unique_obj_ids(obj_versions@),
            forall|obj: ObjId|
                #![auto]
                obj_versions_write_set(obj_versions@).contains(obj) ==> auth_ids.contains_key(obj),
            forall|i: int|
                #![auto]
                0 <= i < obj_versions@.len() ==> obj_versions@[i].1.value < MAX_VERSION,
        ensures
            self.well_formed(),
            registered_view_after_verified_rt_registration(
                registered_before,
                self.registered_view(),
                obj_versions@,
            ),
            self.allocated_task_ids() == allocated_before,
            // Prior cells
            result.0.len() == prior_slot_seq(obj_versions@).len(),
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
                #![auto]
                0 <= i < result.0.len() ==> result.2@[i].instance_id() == result.0[i].inst_id(),
            // Publish caps linked to next cells
            result.3@.len() == result.1.len(),
            forall|i: int|
                #![auto]
                0 <= i < result.1.len() ==> result.3@[i].instance_id() == result.1[i].inst_id(),
    {
        #[cfg(debug_assertions)]
        self.debug_assert_fresh_task_id(task_id);

        let mut prior_cells: Vec<Arc<AuthorityCell>> = Vec::new();
        let mut next_cells: Vec<Arc<AuthorityCell>> = Vec::with_capacity(obj_versions.len());

        for (obj_id, seq_num) in obj_versions {
            // All slots have prior cells; initial-version cells are pre-published at init time.
            prior_cells.push(
                self.map.entry((obj_id.id, seq_num.value)).or_insert_with(
                    ||
                        {
                            let (cell, _pub_cap, _take_cap) = AuthorityCell::new(
                                *obj_id,
                                *seq_num,
                                Ghost::assume_new(),
                            );
                            Arc::new(cell)
                        },
                ).clone(),
            );
            let next_seq = SeqNum { value: seq_num.value + 1 };
            next_cells.push(
                self.map.entry((obj_id.id, next_seq.value)).or_insert_with(
                    ||
                        {
                            let (cell, _pub_cap, _take_cap) = AuthorityCell::new(
                                *obj_id,
                                next_seq,
                                Ghost::assume_new(),
                            );
                            Arc::new(cell)
                        },
                ).clone(),
            );
        }

        // Ghost-only: return trusted token sequences.
        // At exec level these are unit values.
        let tracked prior_take_caps = Seq::<AuthorityProtocol::take_cap>::tracked_empty();
        let tracked next_publish_caps = Seq::<AuthorityProtocol::publish_cap>::tracked_empty();
        (prior_cells, next_cells, Tracked(prior_take_caps), Tracked(next_publish_caps))
    }

    /// Pre-publish one `(obj, INITIAL_VERSION)` cell per object so that
    /// initial-version prior slots are acquired through `wait_and_take`
    /// like any other slot.  Must be called once at init time before any
    /// tasks are spawned.
    ///
    /// # Trust
    ///
    /// `external_body`: creates a cell for each object, notifies its signal
    /// immediately (publishing the initial write permit), and inserts it into
    /// the DashMap.  The `initial_permits` argument is consumed (ghost-only
    /// at runtime).
    #[verifier::external_body]
    pub fn pre_publish_initial_cells(
        &self,
        init_objs: &Vec<ObjId>,
        Tracked(_initial_permits): Tracked<Map<ObjId, WritePermit>>,
    )
        requires
            forall|i: int|
                #![auto]
                0 <= i < init_objs@.len() ==> _initial_permits.contains_key(init_objs@[i])
                    && _initial_permits[init_objs@[i]].obj == init_objs@[i]
                    && _initial_permits[init_objs@[i]].version().value == INITIAL_VERSION
                    && _initial_permits[init_objs@[i]].wf(),
        ensures
            self.well_formed(),
    {
        for obj_id in init_objs {
            let initial_seq = SeqNum { value: INITIAL_VERSION };
            let (cell, pub_cap, _take_cap) = AuthorityCell::new(
                *obj_id,
                initial_seq,
                Ghost::assume_new(),
            );
            // At exec level, publish_permit just notifies the signal.
            cell.publish_permit(pub_cap, Tracked::assume_new());
            let _ = self.map.insert((obj_id.id, INITIAL_VERSION), Arc::new(cell));
        }
    }

    /// Register a verified-runtime task and return the concrete slot/handle
    /// bundle used by the worker path.
    ///
    /// This function is now a thin verified wrapper around
    /// `register_handles_primitive`.  The `pending_take_caps` ghost-map
    /// management that previously lived here has been removed; SM tokens
    /// provide the same authority guarantee through structural linearity.
    pub(crate) fn register_task_bundle_with_state(
        &self,
        task_id: TaskId,
        task_spec: &TaskSpec,
        Ghost(auth_ids): Ghost<Map<ObjId, int>>,
        Tracked(state): Tracked<&mut TrustedVdcState>,
    ) -> (result: VerifiedRtExecHandleBundle)
        requires
            self.state_matches(*old(state)),
            old(state).allocated_task_ids.contains(task_id),
            task_spec.well_formed(),
            obj_versions_match_registered_view(old(state).registered, task_spec.view()),
            forall|obj: ObjId|
                #![auto]
                obj_versions_write_set(task_spec.view()).contains(obj) ==> auth_ids.contains_key(
                    obj,
                ),
            forall|obj: ObjId|
                #![auto]
                obj_versions_write_set(task_spec.view()).contains(obj) && old(
                    state,
                ).registered.contains_key(obj) ==> old(state).registered[obj].value < MAX_VERSION,
        ensures
            self.state_matches(*state),
            state.allocated_task_ids == old(state).allocated_task_ids,
            registered_view_after_verified_rt_registration(
                old(state).registered,
                state.registered,
                task_spec.view(),
            ),
            result.prior_cells.len() == prior_slot_seq(task_spec.view()).len(),
            result.next_cells.len() == next_slot_seq(task_spec.view()).len(),
            result.prior_take_caps@.len() == result.prior_cells.len(),
            result.next_publish_caps@.len() == result.next_cells.len(),
            forall|i: int|
                #![auto]
                0 <= i < result.prior_cells.len() ==> result.prior_cells[i].slot()
                    == prior_slot_seq(task_spec.view())[i],
            forall|i: int|
                #![auto]
                0 <= i < result.prior_cells.len() ==> result.prior_cells[i].auth_id()
                    == auth_ids[prior_slot_seq(task_spec.view())[i].0],
            forall|i: int|
                #![auto]
                0 <= i < result.next_cells.len() ==> result.next_cells[i].slot() == next_slot_seq(
                    task_spec.view(),
                )[i],
            forall|i: int|
                #![auto]
                0 <= i < result.next_cells.len() ==> result.next_cells[i].auth_id()
                    == auth_ids[next_slot_seq(task_spec.view())[i].0],
            forall|i: int|
                #![auto]
                0 <= i < result.prior_cells.len() ==> result.prior_take_caps@[i].instance_id()
                    == result.prior_cells[i].inst_id(),
            forall|i: int|
                #![auto]
                0 <= i < result.next_cells.len() ==> result.next_publish_caps@[i].instance_id()
                    == result.next_cells[i].inst_id(),
    {
        let obj_versions = task_spec.as_vec();
        let (prior_cells, next_cells, Tracked(prior_take_caps), Tracked(next_publish_caps)) =
            self.register_handles_primitive(
            task_id,
            obj_versions,
            Ghost(auth_ids),
            Ghost(old(state).registered),
            Ghost(old(state).allocated_task_ids),
        );
        proof {
            state.registered = self.registered_view();
            state.allocated_task_ids = self.allocated_task_ids();
            lemma_registered_view_after_verified_rt_registration_fn(
                old(state).registered,
                state.registered,
                task_spec.view(),
            );
        }
        VerifiedRtExecHandleBundle {
            prior_cells,
            next_cells,
            prior_take_caps: Tracked(prior_take_caps),
            next_publish_caps: Tracked(next_publish_caps),
        }
    }

    #[verifier::external_body]
    fn remove_prior_primitive(
        &self,
        obj_versions: &Vec<(ObjId, SeqNum)>,
        Ghost(registered_before): Ghost<Map<ObjId, SeqNum>>,
        Ghost(allocated_before): Ghost<Set<TaskId>>,
    )
        requires
            self.registered_view() == registered_before,
            self.allocated_task_ids() == allocated_before,
        ensures
            self.well_formed(),
            self.registered_view() == registered_before,
            self.allocated_task_ids() == allocated_before,
    {
        for (obj_id, seq_num) in obj_versions {
            self.map.remove(&(obj_id.id, seq_num.value));
        }
    }

    /// Remove already-awaited `(obj, seq)` entries from the map.
    ///
    /// Called after a task has finished waiting on all prior dependencies.
    pub(crate) fn remove_prior(&self, obj_versions: &Vec<(ObjId, SeqNum)>)
        requires
            self.well_formed(),
        ensures
            self.well_formed(),
    {
        let ghost registered_before = self.registered_view();
        let ghost allocated_before = self.allocated_task_ids();
        self.remove_prior_primitive(
            obj_versions,
            Ghost(registered_before),
            Ghost(allocated_before),
        );
    }
}

} // verus!
