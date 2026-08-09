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

/// Crate-private witness type used to seal `VTaskId` construction.
///
/// The inner `()` is a positional private field, so external crates cannot
/// name or construct a `VTaskIdSeal` — they can only receive one indirectly
/// as part of a `VTaskId` minted by this module.
pub struct VTaskIdSeal(());

/// Typestate token proving a task ID was minted by `TrustedVdc`.
///
/// Task-ID freshness is a Verus postcondition on `next_task_id_primitive`
/// (`!allocated_before.contains(id)`).  `VTaskId` lifts that discipline to
/// the Rust type system: the `_seal` field's type (`VTaskIdSeal`) is
/// unconstructable outside this module, so the only way an external caller
/// can produce a `VTaskId` is through `next_task_id_with_state`, and the
/// non-`Copy` representation forces it to be consumed linearly by
/// `register_handles_primitive`.  This replaces the former runtime
/// `DebugTaskIdTracker` side channel with a zero-cost compile-time check.
pub struct VTaskId {
    pub id: u64,
    pub _seal: VTaskIdSeal,
}

/// Synchronous versioned dependency controller.
///
/// Thread-safe: the slot map uses `DashMap` (sharded concurrent map) for
/// fine-grained locking. Tasks touching different objects contend on
/// different shards.
struct AuthorityCellEntry {
    cell: Arc<AuthorityCell>,
    publish_cap: Option<Tracked<AuthorityProtocol::publish_cap>>,
    /// The cell's `phase` token, stored alongside `publish_cap` (same owner: the
    /// publisher).  Taken together with `publish_cap` when a task claims this
    /// cell as one of its *next* (successor) cells.
    phase: Option<Tracked<AuthorityProtocol::phase>>,
    take_cap: Option<Tracked<AuthorityProtocol::take_cap>>,
}

#[verifier::external_body]
pub struct TrustedVdc {
    map: dashmap::DashMap<(u64, u64), AuthorityCellEntry, crate::framework::fxhash::FxBuildHasher>,
    initial_version: u64,
    next_id: AtomicU64,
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
    /// The authority id recorded for each object at genesis publish time.
    ///
    /// This pins the `Ghost(auth_ids)` discipline of the trusted primitives:
    /// `register_task_bundle_with_state` and `take_terminal_cell` require the
    /// caller-supplied `auth_ids` map to agree with this recorded map, so no
    /// verified caller can obtain a trusted auth-id claim about an object's
    /// cells that differs from the ids its cells were actually created with
    /// (e.g. by pairing the VDC with a second, freshly-minted
    /// `ConcurrentRtState`).
    pub ghost auth_ids: Map<ObjId, int>,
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
    /// The `phase` token for each next cell, paired positionally with
    /// `next_publish_caps`.  The publisher flips it `Pending → Ready` in
    /// `do_publish` and relays it through the cell's `GhostOneShot`.
    pub next_phases: Tracked<Seq<AuthorityProtocol::phase>>,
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
            map: dashmap::DashMap::with_hasher(crate::framework::fxhash::FxBuildHasher),
            initial_version: INITIAL_VERSION,
            next_id: AtomicU64::new(0),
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
            state.auth_ids == Map::<ObjId, int>::empty(),
    {
        TrustedVdcState {
            registered: Map::empty(),
            allocated_task_ids: Set::empty(),
            auth_ids: Map::empty(),
        }
    }

    #[verifier::external_body]
    fn next_task_id_primitive(
        &self,
        Ghost(registered_before): Ghost<Map<ObjId, SeqNum>>,
        Ghost(allocated_before): Ghost<Set<TaskId>>,
    ) -> (task: VTaskId)
        requires
            self.registered_view() == registered_before,
            self.allocated_task_ids() == allocated_before,
        ensures
            self.well_formed(),
            self.registered_view() == registered_before,
            self.allocated_task_ids() == allocated_before.insert(task.id),
            !allocated_before.contains(task.id),
    {
        VTaskId { id: self.next_id.fetch_add(1, Ordering::Relaxed), _seal: VTaskIdSeal(()) }
    }

    /// Allocate a task ID while updating the tracked controller state.
    pub fn next_task_id_with_state(&self, Tracked(state): Tracked<&mut TrustedVdcState>) -> (task:
        VTaskId)
        requires
            self.state_matches(*old(state)),
        ensures
            self.state_matches(*state),
            state.registered == old(state).registered,
            state.allocated_task_ids == old(state).allocated_task_ids.insert(task.id),
            !old(state).allocated_task_ids.contains(task.id),
            state.auth_ids == old(state).auth_ids,
    {
        let task = self.next_task_id_primitive(
            Ghost(old(state).registered),
            Ghost(old(state).allocated_task_ids),
        );
        proof {
            state.registered = self.registered_view();
            state.allocated_task_ids = self.allocated_task_ids();
        }
        task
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
    ///
    /// # Cap-availability contract
    ///
    /// The `slot_aligned_with_registered` precondition below (each
    /// `obj_versions[i].1 == registered_version_from_view(registered_before,
    /// obj_versions[i].0)`) makes the internal `Option::take()` calls on
    /// `publish_cap` / `take_cap` formally unreachable for any Verus-verified
    /// caller:
    ///
    /// * Prior slot `(obj, seq)`: at this point `registered[obj] == seq`, so
    ///   no earlier task has claimed `take_cap` on `(obj, seq)` (that would
    ///   have advanced `registered[obj]` past `seq`).
    /// * Next slot `(obj, seq + 1)`: again `registered[obj] == seq`, so no
    ///   earlier task has claimed `publish_cap` on `(obj, seq + 1)` (that
    ///   would have advanced `registered[obj]` to `seq + 1`).
    ///
    /// The `.expect()` sites below are therefore defensive runtime checks on
    /// a Verus-enforced contract, not silent DAG-misuse landmines.
    #[verifier::external_body]
    pub(crate) fn register_handles_primitive(
        &self,
        task: VTaskId,
        obj_versions: &Vec<(ObjId, SeqNum)>,
        Ghost(auth_ids): Ghost<Map<ObjId, int>>,
        Ghost(registered_before): Ghost<Map<ObjId, SeqNum>>,
        Ghost(allocated_before): Ghost<Set<TaskId>>,
    ) -> (result: (
        Vec<Arc<AuthorityCell>>,
        Vec<Arc<AuthorityCell>>,
        Tracked<Seq<AuthorityProtocol::take_cap>>,
        Tracked<Seq<AuthorityProtocol::publish_cap>>,
        Tracked<Seq<AuthorityProtocol::phase>>,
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
            // Cap-availability contract: each slot we're about to claim sits
            // at the current `registered` head, so no earlier task has
            // consumed the corresponding one-shot caps.  See the doc block
            // above for the full argument.
            forall|i: int|
                #![auto]
                0 <= i < obj_versions@.len() ==> obj_versions@[i].1 == registered_version_from_view(
                    registered_before,
                    obj_versions@[i].0,
                ),
            forall|obj: ObjId|
                #![auto]
                registered_before.contains_key(obj) ==> registered_before[obj].value
                    >= INITIAL_VERSION,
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
            // Phase tokens linked to next cells, each still Pending (not yet published).
            result.4@.len() == result.1.len(),
            forall|i: int|
                #![auto]
                0 <= i < result.1.len() ==> result.4@[i].instance_id() == result.1[i].inst_id()
                    && result.4@[i].value() is Pending,
    {
        let _ = task;
        let mut prior_cells: Vec<Arc<AuthorityCell>> = Vec::new();
        let mut next_cells: Vec<Arc<AuthorityCell>> = Vec::with_capacity(obj_versions.len());
        let tracked mut prior_take_caps = Seq::<AuthorityProtocol::take_cap>::tracked_empty();
        let tracked mut next_publish_caps = Seq::<AuthorityProtocol::publish_cap>::tracked_empty();
        let tracked mut next_phases = Seq::<AuthorityProtocol::phase>::tracked_empty();

        for (obj_id, seq_num) in obj_versions {
            // IMPORTANT: a DashMap `entry`/`or_insert_with` guard holds a write
            // lock on the slot's shard until it is dropped. The prior slot
            // `(obj, v)` and the next slot `(obj, v + 1)` can hash to the SAME
            // shard, so we must release the prior guard before locking the next
            // one — otherwise the registering thread re-enters the same shard
            // RwLock and self-deadlocks. Each entry access is therefore scoped.
            // All slots have prior cells; initial-version cells are pre-published at init time.
            {
                let mut prior_entry = self.map.entry((obj_id.id, seq_num.value)).or_insert_with(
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
                prior_cells.push(prior_entry.cell.clone());
                let taken_take_cap = prior_entry.take_cap.take().expect(
                    "take_cap missing: violates cap-availability precondition \
                     (registered_version_from_view == obj_versions[i].1)",
                );
                proof {
                    let Tracked(take_cap) = taken_take_cap;
                    prior_take_caps.tracked_push(take_cap);
                }
            }

            let next_seq = SeqNum { value: seq_num.value + 1 };
            {
                let mut next_entry = self.map.entry((obj_id.id, next_seq.value)).or_insert_with(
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

    /// Store a genesis cell (already published) plus its `take_cap` into the
    /// DashMap so the first task touching `obj` can `wait_and_take` it.
    ///
    /// # Trust
    ///
    /// `external_body`: pure DashMap storage of an already-created cell and its
    /// take token.  Makes **no** ghost-routing claim beyond preserving
    /// `well_formed`; the cell's content and the `take_cap` linkage were
    /// established by the verified `pre_publish_initial_cells` orchestration.
    #[verifier::external_body]
    fn store_genesis_cell(
        &self,
        obj_id: ObjId,
        cell: AuthorityCell,
        Tracked(take_cap): Tracked<AuthorityProtocol::take_cap>,
        Ghost(registered_before): Ghost<Map<ObjId, SeqNum>>,
        Ghost(allocated_before): Ghost<Set<TaskId>>,
    )
        requires
            self.well_formed(),
            self.registered_view() == registered_before,
            self.allocated_task_ids() == allocated_before,
            take_cap.instance_id() == cell.inst_id(),
        ensures
            self.well_formed(),
            self.registered_view() == registered_before,
            self.allocated_task_ids() == allocated_before,
    {
        let _ = self.map.insert(
            (obj_id.id, INITIAL_VERSION),
            AuthorityCellEntry {
                cell: Arc::new(cell),
                publish_cap: None,
                phase: None,
                take_cap: Some(Tracked(take_cap)),
            },
        );
    }

    /// Pre-publish one `(obj, INITIAL_VERSION)` cell per object so that
    /// initial-version prior slots are acquired through `wait_and_take`
    /// like any other slot.  Must be called once at init time before any
    /// tasks are spawned.
    ///
    /// This performs a **real genesis publish**: for each object it creates the
    /// cell, runs the verified `do_publish` (via `publish_permit`) depositing the
    /// genuine initial `WritePermit` and relaying the `Ready` phase token through
    /// the cell's channel, then stores the cell + `take_cap` (DashMap insert is
    /// the only trusted step, isolated in `store_genesis_cell`).  The real chain
    /// starts here.
    pub fn pre_publish_initial_cells(
        &self,
        init_objs: &Vec<ObjId>,
        Tracked(initial_permits): Tracked<Map<ObjId, WritePermit>>,
        Tracked(state): Tracked<&mut TrustedVdcState>,
    )
        requires
            self.state_matches(*old(state)),
            forall|a: int, b: int|
                #![auto]
                0 <= a < b < init_objs@.len() ==> init_objs@[a] != init_objs@[b],
            forall|i: int|
                #![auto]
                0 <= i < init_objs@.len() ==> initial_permits.contains_key(init_objs@[i])
                    && initial_permits[init_objs@[i]].obj == init_objs@[i]
                    && initial_permits[init_objs@[i]].version().value == INITIAL_VERSION
                    && initial_permits[init_objs@[i]].wf(),
            // Genesis is once-per-object: nothing may already be recorded.
            forall|i: int|
                #![auto]
                0 <= i < init_objs@.len() ==> !old(state).auth_ids.contains_key(init_objs@[i]),
        ensures
            self.well_formed(),
            self.state_matches(*state),
            state.registered == old(state).registered,
            state.allocated_task_ids == old(state).allocated_task_ids,
            // The recorded authority ids: exactly the genesis permits' ids.
            forall|i: int|
                #![auto]
                0 <= i < init_objs@.len() ==> state.auth_ids.contains_key(init_objs@[i])
                    && state.auth_ids[init_objs@[i]] == initial_permits[init_objs@[i]].auth_id,
            forall|o: ObjId|
                #![auto]
                old(state).auth_ids.contains_key(o) ==> state.auth_ids.contains_key(o)
                    && state.auth_ids[o] == old(state).auth_ids[o],
            forall|o: ObjId|
                #![auto]
                state.auth_ids.contains_key(o) <==> (old(state).auth_ids.contains_key(o) || exists|
                    i: int,
                |
                    0 <= i < init_objs@.len() && init_objs@[i] == o),
    {
        let tracked mut permits = initial_permits;
        let ghost permits0 = initial_permits;
        let mut i: usize = 0;
        while i < init_objs.len()
            invariant
                self.well_formed(),
                self.registered_view() == old(state).registered,
                self.allocated_task_ids() == old(state).allocated_task_ids,
                state.registered == old(state).registered,
                state.allocated_task_ids == old(state).allocated_task_ids,
                0 <= i <= init_objs@.len(),
                forall|a: int, b: int|
                    #![auto]
                    0 <= a < b < init_objs@.len() ==> init_objs@[a] != init_objs@[b],
                forall|k: int|
                    #![auto]
                    0 <= k < init_objs@.len() ==> !old(state).auth_ids.contains_key(init_objs@[k]),
                forall|k: int|
                    #![auto]
                    i <= k < init_objs@.len() ==> permits.contains_key(init_objs@[k])
                        && permits[init_objs@[k]] == permits0[init_objs@[k]]
                        && permits[init_objs@[k]].obj == init_objs@[k]
                        && permits[init_objs@[k]].version().value == INITIAL_VERSION
                        && permits[init_objs@[k]].wf(),
                // Recorded so far: the first i objects, at their permit's id.
                forall|k: int|
                    #![auto]
                    0 <= k < i ==> state.auth_ids.contains_key(init_objs@[k])
                        && state.auth_ids[init_objs@[k]] == permits0[init_objs@[k]].auth_id,
                forall|o: ObjId|
                    #![auto]
                    old(state).auth_ids.contains_key(o) ==> state.auth_ids.contains_key(o)
                        && state.auth_ids[o] == old(state).auth_ids[o],
                forall|o: ObjId|
                    #![auto]
                    state.auth_ids.contains_key(o) <==> (old(state).auth_ids.contains_key(o)
                        || exists|k: int| 0 <= k < i && init_objs@[k] == o),
            decreases init_objs@.len() - i,
        {
            let obj_id = init_objs[i];
            let initial_seq = SeqNum { value: INITIAL_VERSION };
            let ghost auth_id_g = permits[obj_id].auth_id;
            let (cell, Tracked(pub_cap), Tracked(phase), Tracked(take_cap)) = AuthorityCell::new(
                obj_id,
                initial_seq,
                Ghost(auth_id_g),
            );
            let tracked permit = permits.tracked_remove(obj_id);
            cell.publish_permit(Tracked(pub_cap), Tracked(phase), Tracked(permit));
            self.store_genesis_cell(
                obj_id,
                cell,
                Tracked(take_cap),
                Ghost(old(state).registered),
                Ghost(old(state).allocated_task_ids),
            );
            proof {
                state.auth_ids = state.auth_ids.insert(init_objs@[i as int], auth_id_g);
                // Removing `init_objs[i]` leaves every later (distinct) key intact.
                assert forall|k: int|
                    #![auto]
                    i + 1 <= k < init_objs@.len() implies permits.contains_key(init_objs@[k]) by {
                    assert(init_objs@[i as int] != init_objs@[k]);
                }
            }
            i += 1;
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
        task: VTaskId,
        task_spec: &TaskSpec,
        Ghost(auth_ids): Ghost<Map<ObjId, int>>,
        Tracked(state): Tracked<&mut TrustedVdcState>,
    ) -> (result: VerifiedRtExecHandleBundle)
        requires
            self.state_matches(*old(state)),
            old(state).allocated_task_ids.contains(task.id),
            obj_versions_match_registered_view(old(state).registered, task_spec.view()),
            forall|obj: ObjId|
                #![auto]
                obj_versions_write_set(task_spec.view()).contains(obj) ==> auth_ids.contains_key(
                    obj,
                ),
            // The supplied auth-id map must agree with the ids recorded at
            // genesis; this is what backs the primitive's trusted claim that
            // returned cells route to `auth_ids[obj]`.
            forall|obj: ObjId|
                #![auto]
                obj_versions_write_set(task_spec.view()).contains(obj) ==> old(
                    state,
                ).auth_ids.contains_key(obj) && old(state).auth_ids[obj] == auth_ids[obj],
            forall|obj: ObjId|
                #![auto]
                obj_versions_write_set(task_spec.view()).contains(obj) && old(
                    state,
                ).registered.contains_key(obj) ==> old(state).registered[obj].value < MAX_VERSION,
        ensures
            self.state_matches(*state),
            state.allocated_task_ids == old(state).allocated_task_ids,
            state.auth_ids == old(state).auth_ids,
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
            result.next_phases@.len() == result.next_cells.len(),
            forall|i: int|
                #![auto]
                0 <= i < result.next_cells.len() ==> result.next_phases@[i].instance_id()
                    == result.next_cells[i].inst_id() && result.next_phases@[i].value() is Pending,
    {
        proof {
            use_type_invariant(task_spec);
        }
        let obj_versions = task_spec.as_vec();
        proof {
            // Discharge the cap-availability precondition of
            // `register_handles_primitive`: each obj_versions entry must
            // sit at the current registered head.  Follows per-index from
            // `lemma_registered_match_entry_at_or_after_initial` given
            // `obj_versions_match_registered_view` and
            // `task_spec.well_formed()` (both in hand).
            assert forall|i: int| #![auto] 0 <= i < obj_versions@.len() implies obj_versions@[i].1
                == registered_version_from_view(old(state).registered, obj_versions@[i].0) by {
                lemma_registered_match_entry_at_or_after_initial(
                    old(state).registered,
                    obj_versions@,
                    i,
                );
            }
        }
        let (
            prior_cells,
            next_cells,
            Tracked(prior_take_caps),
            Tracked(next_publish_caps),
            Tracked(next_phases),
        ) = self.register_handles_primitive(
            task,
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
            next_phases: Tracked(next_phases),
        }
    }

    /// Extract the terminal cell for `(obj, seq)` together with its stored,
    /// never-claimed `take_cap`.
    ///
    /// The terminal slot of each written object is created by the object's
    /// last registration as a *next* cell; its `publish_cap`/`phase` are
    /// claimed and consumed by that task's publish, but its `take_cap` is
    /// never claimed — no task has the terminal slot as a *prior*. This
    /// primitive surfaces that stored cap so the dispatcher can run the
    /// verified `wait_and_take` at quiescence (the terminal-permit harvest).
    ///
    /// # Trust
    ///
    /// `external_body`: DashMap retrieval of the entry stored by
    /// `register_handles_primitive`. The postconditions restate, for the
    /// terminal slot, exactly the linking claims registration already made
    /// when it created the entry: slot identity, auth-id routing, and
    /// `take_cap`↔cell instance linking. It surfaces a real stored linear
    /// token; the permit itself is then obtained via the verified
    /// `AuthorityCell::wait_and_take`.
    ///
    /// The auth-id postcondition is only sound if the caller's `auth_ids`
    /// map agrees with the map the cells were actually created under. That
    /// discipline is NOT enforceable here (the map is ghost); it is pinned
    /// by the verified wrapper `take_terminal_cell`, which requires
    /// agreement with `TrustedVdcState.auth_ids` — the ids recorded at
    /// genesis publish. Callers must go through the wrapper.
    ///
    /// The `.expect()`s are defensive: the entry exists and its `take_cap`
    /// is unclaimed whenever `registered_view[obj] == seq` (a taken cap
    /// would have required a registration advancing `registered[obj]` past
    /// `seq`, contradicting the precondition).
    #[verifier::external_body]
    fn take_terminal_cell_primitive(
        &self,
        obj_id: ObjId,
        seq_num: SeqNum,
        Ghost(auth_ids): Ghost<Map<ObjId, int>>,
        Ghost(registered_before): Ghost<Map<ObjId, SeqNum>>,
        Ghost(allocated_before): Ghost<Set<TaskId>>,
    ) -> (result: (Arc<AuthorityCell>, Tracked<AuthorityProtocol::take_cap>))
        requires
            self.registered_view() == registered_before,
            self.allocated_task_ids() == allocated_before,
            registered_before.contains_key(obj_id),
            registered_before[obj_id] == seq_num,
        ensures
            self.well_formed(),
            self.registered_view() == registered_before,
            self.allocated_task_ids() == allocated_before,
            result.0.slot() == (obj_id, seq_num),
            result.0.auth_id() == auth_ids[obj_id],
            result.1@.instance_id() == result.0.inst_id(),
    {
        let mut entry = self.map.get_mut(&(obj_id.id, seq_num.value)).expect(
            "terminal cell missing: harvest ran before the object's last registration",
        );
        let cell = entry.cell.clone();
        let take_cap = entry.take_cap.take().expect(
            "terminal take_cap already claimed: harvest slot is not terminal",
        );
        drop(entry);
        (cell, take_cap)
    }

    /// Verified wrapper for the terminal-cell harvest step.
    ///
    /// Requires the harvested slot to be the object's *current registered
    /// head* (`state.registered[obj] == seq`), i.e. the terminal version of a
    /// quiesced run, and the supplied `auth_ids` map to agree with the ids
    /// recorded at genesis — the discipline backing the primitive's trusted
    /// auth-id claim.
    pub fn take_terminal_cell(
        &self,
        obj_id: ObjId,
        seq_num: SeqNum,
        Ghost(auth_ids): Ghost<Map<ObjId, int>>,
        Tracked(state): Tracked<&TrustedVdcState>,
    ) -> (result: (Arc<AuthorityCell>, Tracked<AuthorityProtocol::take_cap>))
        requires
            self.state_matches(*state),
            state.registered.contains_key(obj_id),
            state.registered[obj_id] == seq_num,
            state.auth_ids.contains_key(obj_id),
            state.auth_ids[obj_id] == auth_ids[obj_id],
        ensures
            result.0.slot() == (obj_id, seq_num),
            result.0.auth_id() == auth_ids[obj_id],
            result.1@.instance_id() == result.0.inst_id(),
    {
        self.take_terminal_cell_primitive(
            obj_id,
            seq_num,
            Ghost(auth_ids),
            Ghost(state.registered),
            Ghost(state.allocated_task_ids),
        )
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
