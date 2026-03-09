// Copyright (c) Mysten Labs, Inc.
// SPDX-License-Identifier: Apache-2.0
//! Synchronous versioned dependency controller for the sync-rt runtime.
//!
//! `SyncVdc` mirrors `runtime::VersionedDependencyController` but lives in
//! the Verus world, providing Verus-visible exec wrappers around the trusted
//! lock/map substrate.
//!
//! # Design
//!
//! The underlying data structure is a `std::sync::RwLock<HashMap<...>>`,
//! replacing the `DashMap` used in the async runtime.  This trades off
//! fine-grained concurrency for simplicity and Verus visibility: the entire
//! map is locked for each insert/lookup, which is acceptable because
//! registrations are short operations.
//!
//! Each `(ObjId, SeqNum)` slot maps to an `Arc<SyncNotify>`.  The predecessor
//! task acquires the "next" slot's `Arc` (to signal on completion); the
//! successor task acquires the "current" slot's `Arc` (to wait on).
//!
//! # Ghost correspondence
//!
//! The exec operations correspond 1-to-1 with the ghost `register_task`
//! from `sync/pessimistic/dep_controller.rs`:
//!
//! | Exec operation                    | Ghost operation                   |
//! |-----------------------------------|-----------------------------------|
//! | `get_prior_and_update` prior slot | `register_task` → permit.deps     |
//! | `get_prior_and_update` next slot  | `register_task` → controller bump |
//! | `remove_prior`                    | (no ghost counterpart — see below)|
//!
//! `remove_prior` removes already-awaited slots from the map; this has no
//! ghost counterpart for the same reason as in the async VDC — see
//! `sync/pessimistic/dep_controller.rs` for the safety argument.
//!
//! This module also contains proof-side helpers that model how sync-rt turns
//! an `obj_versions` list into ghost registration inputs:
//! - `unique_obj_ids` ensures no duplicate `ObjId`s in the input list
//! - `obj_versions_write_set` projects the list to the write-set view used
//!   by the ghost controller
//! - `first_seq_for_obj` / `first_occurrence_map` capture the per-object
//!   version mapping (with uniqueness, first occurrence = only occurrence)
//! - `obj_versions_match_registered` / `permit_matches_first_occurrence`
//!   make the runtime version-consistency assumption explicit
//! - `WaitWitness` provides the proof-side meaning of one prior handle
//! - `SyncRtRegistrationWitness` bundles registration with local wait/signal
//!   ghost evidence
//! - `register_task_model` wraps the existing ghost `register_task` transition
//!   in a sync-rt-specific proof API
use core::sync::atomic::{AtomicU64, Ordering};
use std::collections::{HashMap, HashSet};
use std::sync::{Arc, RwLock};
use std::vec::Vec;

use super::signal::SyncNotify;
use crate::framework::ghost_state::{DepState, Permit};
use crate::framework::types::*;
use crate::sync::pessimistic::dep_controller::{
    controller_inv, register_task, registered_version, DepController, Registration,
};
use vstd::map::Map;
use vstd::prelude::*;
use vstd::seq::Seq;
use vstd::set::Set;

verus! {

// =============================================================================
// EXEC VDC
// =============================================================================
/// Synchronous versioned dependency controller.
///
/// Thread-safe: all interior mutation is guarded by an `RwLock`.
#[verifier::external_body]
pub struct SyncVdc {
    map: RwLock<HashMap<(u64, u64), Arc<SyncNotify>>>,
    initial_version: u64,
    next_id: AtomicU64,
    #[cfg(debug_assertions)]
    seen_ids: RwLock<HashSet<u64>>,
}

/// Tracked ghost state for one `SyncVdc` instance.
///
/// This is the controller-side permission object that lets exec wrappers
/// specify state evolution across interior mutation.
pub tracked struct SyncVdcState {
    pub ghost registered: Map<ObjId, SeqNum>,
    pub ghost allocated_task_ids: Set<TaskId>,
}

/// Concrete slot/handle artifacts returned by one sync-rt registration.
pub struct SyncRtExecHandleBundle {
    pub prior_slots: Vec<(ObjId, SeqNum)>,
    pub next_slots: Vec<(ObjId, SeqNum)>,
    pub prior_handles: Vec<Arc<SyncNotify>>,
    pub next_handles: Vec<Arc<SyncNotify>>,
}

impl SyncVdc {
    /// Create a new, empty controller.
    #[verifier::external_body]
    pub fn new() -> (result: Self)
        ensures
            result.registered_view() == Map::<ObjId, SeqNum>::empty(),
            result.allocated_task_ids() == Set::<TaskId>::empty(),
            result.well_formed(),
    {
        SyncVdc {
            map: RwLock::new(HashMap::new()),
            initial_version: INITIAL_VERSION,
            next_id: AtomicU64::new(0),
            #[cfg(debug_assertions)]
            seen_ids: RwLock::new(HashSet::new()),
        }
    }

    /// Ghost view of the controller's per-object registered versions.
    pub uninterp spec fn registered_view(&self) -> Map<ObjId, SeqNum>;

    /// Ghost view of task IDs returned by `next_task_id`.
    pub uninterp spec fn allocated_task_ids(&self) -> Set<TaskId>;

    /// Controller well-formedness.
    pub open spec fn well_formed(&self) -> bool {
        forall|obj: ObjId|
            self.registered_view().contains_key(obj) ==> self.registered_view()[obj].value
                >= INITIAL_VERSION
    }

    /// Relation between the exec controller and its tracked ghost state.
    pub open spec fn state_matches(&self, state: SyncVdcState) -> bool {
        &&& self.well_formed()
        &&& self.registered_view() == state.registered
        &&& self.allocated_task_ids() == state.allocated_task_ids
    }

    /// Build the initial tracked state for a freshly created controller.
    pub proof fn init_state(&self) -> (tracked state: SyncVdcState)
        requires
            self.registered_view() == Map::<ObjId, SeqNum>::empty(),
            self.allocated_task_ids() == Set::<TaskId>::empty(),
            self.well_formed(),
        ensures
            self.state_matches(state),
    {
        SyncVdcState { registered: Map::empty(), allocated_task_ids: Set::empty() }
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

    /// Allocate a fresh, unique task ID.
    ///
    /// Uses a monotonic counter — guarantees uniqueness over the lifetime of
    /// this controller, satisfying the ghost model's
    /// `!completed_tasks.contains(task_id)` precondition.
    pub fn next_task_id(&self) -> (id: u64)
        ensures
            self.well_formed(),
            self.allocated_task_ids().contains(id),
    {
        let ghost registered_before = self.registered_view();
        let ghost allocated_before = self.allocated_task_ids();
        self.next_task_id_primitive(Ghost(registered_before), Ghost(allocated_before))
    }

    /// Allocate a task ID while updating the tracked controller state.
    pub fn next_task_id_with_state(&self, Tracked(state): Tracked<&mut SyncVdcState>) -> (id: u64)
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
            *state =
            SyncVdcState {
                registered: self.registered_view(),
                allocated_task_ids: self.allocated_task_ids(),
            };
        }
        id
    }

    /// Check whether an `(obj, seq)` slot has an associated signal.
    #[verifier::external_body]
    pub fn has_signal_for(&self, obj_id: ObjId, seq_num: SeqNum) -> (result: bool) {
        self.map.read().unwrap().contains_key(&(obj_id.id, seq_num.value))
    }

    /// Get-or-create a `SyncNotify` for the given `(obj, seq)` slot.
    ///
    /// If the slot already has a signal (created by a predecessor), returns it.
    /// Otherwise, creates a fresh signal and inserts it.
    ///
    /// Takes a write lock unconditionally.  This is simpler than
    /// read-then-upgrade and sufficient because registrations are short.
    #[verifier::external_body]
    fn get_or_create(&self, obj_id: ObjId, seq_num: SeqNum) -> (result: Arc<SyncNotify>)
        ensures
            result.slot() == (obj_id, seq_num),
    {
        let mut guard = self.map.write().unwrap();
        guard.entry((obj_id.id, seq_num.value)).or_insert_with(
            || Arc::new(SyncNotify::new(obj_id, seq_num)),
        ).clone()
    }

    #[cfg(debug_assertions)]
    #[verifier::external_body]
    fn debug_assert_fresh_task_id(&self, task_id: u64) {
        let mut seen = self.seen_ids.write().unwrap();
        debug_assert!(
            seen.insert(task_id),
            "duplicate task_id {task_id}: violates !completed_tasks.contains(task_id)"
        );
    }

    /// Compute the prior and successor slots implied by one registration.
    pub(crate) fn compute_slots(
        obj_versions: &Vec<(ObjId, SeqNum)>,
        ignore_prior: bool,
        ignore_next: bool,
    ) -> (result: (Vec<(ObjId, SeqNum)>, Vec<(ObjId, SeqNum)>))
        requires
            unique_obj_ids(obj_versions@),
            forall|i: int| 0 <= i < obj_versions@.len() ==> obj_versions@[i].1.value < u64::MAX,
        ensures
            !ignore_prior ==> prior_slots_match_obj_versions(result.0@, obj_versions@),
            ignore_prior ==> result.0.len() == 0,
            !ignore_next ==> next_slots_match_obj_versions(result.1@, obj_versions@),
            ignore_next ==> result.1.len() == 0,
    {
        let mut prior_slots = Vec::with_capacity(obj_versions.len());
        let mut next_slots = Vec::with_capacity(obj_versions.len());
        let mut i = 0usize;
        while i < obj_versions.len()
            invariant
                i <= obj_versions.len(),
                prior_slots@ == if ignore_prior {
                    Seq::<(ObjId, SeqNum)>::empty()
                } else {
                    prior_slot_seq(obj_versions@.take(i as int))
                },
                next_slots@ == if ignore_next {
                    Seq::<(ObjId, SeqNum)>::empty()
                } else {
                    next_slot_seq(obj_versions@.take(i as int))
                },
                forall|k: int| 0 <= k < obj_versions@.len() ==> obj_versions@[k].1.value < u64::MAX,
            decreases obj_versions.len() - i,
        {
            let (obj_id, seq_num) = obj_versions[i];
            assert(seq_num.value < u64::MAX);
            if seq_num.value > INITIAL_VERSION && !ignore_prior {
                prior_slots.push((obj_id, seq_num));
            }
            if !ignore_next {
                next_slots.push((obj_id, seq_num.next_exec()));
            }
            proof {
                let prefix = obj_versions@.take(i as int);
                let next_prefix = obj_versions@.take((i + 1) as int);
                assert(next_prefix =~= prefix.push((obj_id, seq_num)));
                if ignore_prior {
                    assert(prior_slots@ == Seq::<(ObjId, SeqNum)>::empty());
                } else {
                    lemma_prior_slot_seq_push(prefix, (obj_id, seq_num));
                    if seq_num.value > INITIAL_VERSION {
                        assert(prior_slots@ == prior_slot_seq(prefix).push((obj_id, seq_num)));
                    } else {
                        assert(prior_slots@ == prior_slot_seq(prefix));
                    }
                    assert(prior_slots@ == prior_slot_seq(next_prefix));
                }
                if ignore_next {
                    assert(next_slots@ == Seq::<(ObjId, SeqNum)>::empty());
                } else {
                    lemma_next_slot_seq_push(prefix, (obj_id, seq_num));
                    assert(next_slots@ == next_slot_seq(prefix).push(
                        (obj_id, seq_num.next_spec()),
                    ));
                    assert(next_slots@ == next_slot_seq(next_prefix));
                }
            }
            i += 1;
        }
        proof {
            assert(i == obj_versions.len());
            assert(obj_versions@.take(i as int) =~= obj_versions@);
            if ignore_prior {
                assert(prior_slots@ == Seq::<(ObjId, SeqNum)>::empty());
                assert(prior_slots.len() == 0);
            } else {
                assert(prior_slots@ == prior_slot_seq(obj_versions@));
                lemma_prior_slot_seq_matches_obj_versions(obj_versions@);
                assert(prior_slots_match_obj_versions(prior_slots@, obj_versions@));
            }
            if ignore_next {
                assert(next_slots@ == Seq::<(ObjId, SeqNum)>::empty());
                assert(next_slots.len() == 0);
            } else {
                assert(next_slots@ == next_slot_seq(obj_versions@));
                lemma_next_slot_seq_matches_obj_versions(obj_versions@);
                assert(next_slots_match_obj_versions(next_slots@, obj_versions@));
            }
        }
        (prior_slots, next_slots)
    }

    #[verifier::external_body]
    fn get_prior_and_update_primitive(
        &self,
        task_id: u64,
        prior_slots: &Vec<(ObjId, SeqNum)>,
        next_slots: &Vec<(ObjId, SeqNum)>,
        Ghost(obj_versions): Ghost<Seq<(ObjId, SeqNum)>>,
        Ghost(registered_before): Ghost<Map<ObjId, SeqNum>>,
        Ghost(allocated_before): Ghost<Set<TaskId>>,
    ) -> (result: (Vec<Arc<SyncNotify>>, Vec<Arc<SyncNotify>>))
        requires
            self.registered_view() == registered_before,
            self.allocated_task_ids() == allocated_before,
            unique_obj_ids(obj_versions),
        ensures
            self.well_formed(),
            registered_view_after_sync_rt_registration(
                registered_before,
                self.registered_view(),
                obj_versions,
            ),
            self.allocated_task_ids() == allocated_before,
            result.0.len() == prior_slots.len(),
            result.1.len() == next_slots.len(),
            forall|i: int| 0 <= i < result.0.len() ==> result.0[i].slot() == prior_slots[i],
            forall|i: int| 0 <= i < result.1.len() ==> result.1[i].slot() == next_slots[i],
    {
        #[cfg(debug_assertions)]
        self.debug_assert_fresh_task_id(task_id);

        let mut prior_handles = Vec::with_capacity(prior_slots.len());
        let mut next_handles = Vec::with_capacity(next_slots.len());

        for (obj_id, seq_num) in prior_slots {
            prior_handles.push(self.get_or_create(*obj_id, *seq_num));
        }
        for (obj_id, seq_num) in next_slots {
            next_handles.push(self.get_or_create(*obj_id, *seq_num));
        }

        (prior_handles, next_handles)
    }

    /// Register `task_id` for the given `obj_versions` and return:
    ///   - `prior_handles`: `SyncNotify` arcs to **wait** on (one per obj where
    ///     `seq > initial_version` and `!ignore_prior`)
    ///   - `next_handles`: `SyncNotify` arcs to **signal** after the body
    ///     completes (one per obj where `!ignore_next`)
    ///
    /// # Precondition
    /// Callers must ensure `obj_versions` contains no duplicate `ObjId`s.
    ///
    /// # Panics (debug builds)
    /// Panics if `task_id` was already registered, catching violations of
    /// the ghost `!completed_tasks.contains(task_id)` precondition.
    pub(crate) fn get_prior_and_update(
        &self,
        task_id: u64,
        obj_versions: &Vec<(ObjId, SeqNum)>,
        ignore_prior: bool,
        ignore_next: bool,
    ) -> (result: (Vec<Arc<SyncNotify>>, Vec<Arc<SyncNotify>>))
        requires
            self.well_formed(),
            unique_obj_ids(obj_versions@),
            forall|i: int| 0 <= i < obj_versions@.len() ==> obj_versions@[i].1.value < u64::MAX,
        ensures
            self.well_formed(),
    {
        let ghost registered_before = self.registered_view();
        let ghost allocated_before = self.allocated_task_ids();
        let (prior_slots, next_slots) = Self::compute_slots(
            obj_versions,
            ignore_prior,
            ignore_next,
        );
        self.get_prior_and_update_primitive(
            task_id,
            &prior_slots,
            &next_slots,
            Ghost(obj_versions@),
            Ghost(registered_before),
            Ghost(allocated_before),
        )
    }

    /// Register a normal sync-rt task while updating the tracked controller state.
    ///
    /// This is the proof-carrying controller-side wrapper for the public
    /// `get_prior_and_update(..., false, false)` path used by `spawn_task_sync`.
    pub fn register_task_with_state(
        &self,
        task_id: TaskId,
        obj_versions: &Vec<(ObjId, SeqNum)>,
        Tracked(state): Tracked<&mut SyncVdcState>,
    ) -> (result: (Vec<Arc<SyncNotify>>, Vec<Arc<SyncNotify>>))
        requires
            self.state_matches(*old(state)),
            old(state).allocated_task_ids.contains(task_id),
            unique_obj_ids(obj_versions@),
            forall|i: int| 0 <= i < obj_versions@.len() ==> obj_versions@[i].1.value < u64::MAX,
            obj_versions_match_registered_view(old(state).registered, obj_versions@),
            forall|obj: ObjId|
                obj_versions_write_set(obj_versions@).contains(obj) && old(
                    state,
                ).registered.contains_key(obj) ==> old(state).registered[obj].value < u64::MAX,
        ensures
            self.state_matches(*state),
            state.allocated_task_ids == old(state).allocated_task_ids,
            registered_view_after_sync_rt_registration(
                old(state).registered,
                state.registered,
                obj_versions@,
            ),
    {
        let bundle = self.register_task_bundle_with_state(task_id, obj_versions, Tracked(state));
        let SyncRtExecHandleBundle { prior_slots: _, next_slots: _, prior_handles, next_handles } =
            bundle;
        (prior_handles, next_handles)
    }

    /// Register a normal sync-rt task and return the concrete slot/handle
    /// bundle used by the worker path.
    pub fn register_task_bundle_with_state(
        &self,
        task_id: TaskId,
        obj_versions: &Vec<(ObjId, SeqNum)>,
        Tracked(state): Tracked<&mut SyncVdcState>,
    ) -> (result: SyncRtExecHandleBundle)
        requires
            self.state_matches(*old(state)),
            old(state).allocated_task_ids.contains(task_id),
            unique_obj_ids(obj_versions@),
            forall|i: int| 0 <= i < obj_versions@.len() ==> obj_versions@[i].1.value < u64::MAX,
            obj_versions_match_registered_view(old(state).registered, obj_versions@),
            forall|obj: ObjId|
                obj_versions_write_set(obj_versions@).contains(obj) && old(
                    state,
                ).registered.contains_key(obj) ==> old(state).registered[obj].value < u64::MAX,
        ensures
            self.state_matches(*state),
            state.allocated_task_ids == old(state).allocated_task_ids,
            registered_view_after_sync_rt_registration(
                old(state).registered,
                state.registered,
                obj_versions@,
            ),
            prior_slots_match_obj_versions(result.prior_slots@, obj_versions@),
            next_slots_match_obj_versions(result.next_slots@, obj_versions@),
            result.prior_handles.len() == result.prior_slots.len(),
            result.next_handles.len() == result.next_slots.len(),
            forall|i: int|
                0 <= i < result.prior_handles.len() ==> result.prior_handles[i].slot()
                    == result.prior_slots[i],
            forall|i: int|
                0 <= i < result.next_handles.len() ==> result.next_handles[i].slot()
                    == result.next_slots[i],
    {
        let (prior_slots, next_slots) = Self::compute_slots(obj_versions, false, false);
        let (prior_handles, next_handles) = self.get_prior_and_update_primitive(
            task_id,
            &prior_slots,
            &next_slots,
            Ghost(obj_versions@),
            Ghost(old(state).registered),
            Ghost(old(state).allocated_task_ids),
        );
        proof {
            *state =
            SyncVdcState {
                registered: self.registered_view(),
                allocated_task_ids: self.allocated_task_ids(),
            };
        }
        SyncRtExecHandleBundle { prior_slots, next_slots, prior_handles, next_handles }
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
        let mut guard = self.map.write().unwrap();
        for (obj_id, seq_num) in obj_versions {
            guard.remove(&(obj_id.id, seq_num.value));
        }
    }

    /// Remove already-awaited `(obj, seq)` entries from the map.
    ///
    /// Called after a task has finished waiting on all prior dependencies.
    /// This cleanup has no ghost-model counterpart — see the doc on
    /// `SyncVdc::get_prior_and_update` for the safety argument.
    pub fn remove_prior(&self, obj_versions: &Vec<(ObjId, SeqNum)>)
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

    /// Cleanup wrapper that preserves the tracked controller state.
    pub fn remove_prior_with_state(
        &self,
        obj_versions: &Vec<(ObjId, SeqNum)>,
        Tracked(state): Tracked<&mut SyncVdcState>,
    )
        requires
            self.state_matches(*old(state)),
        ensures
            self.state_matches(*state),
            state.registered == old(state).registered,
            state.allocated_task_ids == old(state).allocated_task_ids,
    {
        self.remove_prior_primitive(
            obj_versions,
            Ghost(old(state).registered),
            Ghost(old(state).allocated_task_ids),
        );
        proof {
            *state =
            SyncVdcState {
                registered: self.registered_view(),
                allocated_task_ids: self.allocated_task_ids(),
            };
        }
    }
}

// =============================================================================
// GHOST REGISTRATION MODEL
// =============================================================================
/// No two entries in `obj_versions` share the same `ObjId`.
pub open spec fn unique_obj_ids(obj_versions: Seq<(ObjId, SeqNum)>) -> bool {
    forall|i: int, j: int|
        0 <= i < j < obj_versions.len() ==> obj_versions[i].0 != obj_versions[j].0
}

/// The set of objects mentioned by a sync-rt `obj_versions` list.
///
/// This intentionally collapses duplicate `(obj, seq)` entries to a pure object
/// set, matching the write-set view used by the ghost `register_task` model.
pub open spec fn obj_versions_write_set(obj_versions: Seq<(ObjId, SeqNum)>) -> Set<ObjId> {
    Set::new(|obj: ObjId| exists|i: int| 0 <= i < obj_versions.len() && obj_versions[i].0 == obj)
}

/// The sequence number associated with `obj` in `obj_versions`.
///
/// With the `unique_obj_ids` precondition on the API, each object appears
/// at most once, so "first occurrence" is the only occurrence.
pub open spec fn first_seq_for_obj(obj_versions: Seq<(ObjId, SeqNum)>, obj: ObjId) -> SeqNum
    recommends
        obj_versions_write_set(obj_versions).contains(obj),
{
    let i = choose|i: int|
        0 <= i < obj_versions.len() && obj_versions[i].0 == obj && forall|j: int|
            0 <= j < i ==> obj_versions[j].0 != obj;
    obj_versions[i].1
}

/// The defaulting registered-version view used by `SyncVdc`.
pub open spec fn registered_version_from_view(
    registered: Map<ObjId, SeqNum>,
    obj: ObjId,
) -> SeqNum {
    if registered.contains_key(obj) {
        registered[obj]
    } else {
        SeqNum { value: INITIAL_VERSION }
    }
}

/// Sync-rt version-consistency phrased directly over a `SyncVdc` registered view.
pub open spec fn obj_versions_match_registered_view(
    registered: Map<ObjId, SeqNum>,
    obj_versions: Seq<(ObjId, SeqNum)>,
) -> bool {
    forall|obj: ObjId|
        obj_versions_write_set(obj_versions).contains(obj) ==> first_occurrence_map(
            obj_versions,
        )[obj] == registered_version_from_view(registered, obj)
}

/// Ghost post-state of the registered view after one sync-rt registration.
pub open spec fn registered_view_after_sync_rt_registration(
    old_registered: Map<ObjId, SeqNum>,
    new_registered: Map<ObjId, SeqNum>,
    obj_versions: Seq<(ObjId, SeqNum)>,
) -> bool
    recommends
        forall|obj: ObjId|
            obj_versions_write_set(obj_versions).contains(obj) ==> registered_version_from_view(
                old_registered,
                obj,
            ).value < u64::MAX,
{
    &&& forall|obj: ObjId|
        obj_versions_write_set(obj_versions).contains(obj) ==> new_registered.contains_key(obj)
            && new_registered[obj] == registered_version_from_view(old_registered, obj).next_spec()
    &&& forall|obj: ObjId|
        !obj_versions_write_set(obj_versions).contains(obj) && old_registered.contains_key(obj)
            ==> new_registered.contains_key(obj) && new_registered[obj] == old_registered[obj]
}

/// The concrete prior-slot sequence contains exactly the non-initial
/// `(obj, seq)` entries from `obj_versions`.
pub open spec fn prior_slot_seq(obj_versions: Seq<(ObjId, SeqNum)>) -> Seq<(ObjId, SeqNum)>
    decreases obj_versions.len(),
{
    if obj_versions.len() == 0 {
        Seq::empty()
    } else {
        let prefix = obj_versions.take(obj_versions.len() - 1);
        let last = obj_versions[obj_versions.len() - 1];
        if last.1.value > INITIAL_VERSION {
            prior_slot_seq(prefix).push(last)
        } else {
            prior_slot_seq(prefix)
        }
    }
}

/// The concrete successor-slot sequence for `obj_versions`.
pub open spec fn next_slot_seq(obj_versions: Seq<(ObjId, SeqNum)>) -> Seq<(ObjId, SeqNum)>
    decreases obj_versions.len(),
{
    if obj_versions.len() == 0 {
        Seq::empty()
    } else {
        let prefix = obj_versions.take(obj_versions.len() - 1);
        let last = obj_versions[obj_versions.len() - 1];
        next_slot_seq(prefix).push((last.0, last.1.next_spec()))
    }
}

pub open spec fn prior_slots_match_obj_versions(
    prior_slots: Seq<(ObjId, SeqNum)>,
    obj_versions: Seq<(ObjId, SeqNum)>,
) -> bool {
    &&& forall|i: int|
        0 <= i < prior_slots.len() ==> exists|j: int|
            0 <= j < obj_versions.len() && #[trigger] prior_slots[i] == obj_versions[j]
                && prior_slots[i].1.value > INITIAL_VERSION
    &&& forall|j: int|
        0 <= j < obj_versions.len() && #[trigger] obj_versions[j].1.value > INITIAL_VERSION
            ==> exists|i: int|
            0 <= i < prior_slots.len() && #[trigger] prior_slots[i] == obj_versions[j]
}

/// The concrete next-slot sequence contains exactly the successor slot for
/// each `(obj, seq)` entry in `obj_versions`.
pub open spec fn next_slots_match_obj_versions(
    next_slots: Seq<(ObjId, SeqNum)>,
    obj_versions: Seq<(ObjId, SeqNum)>,
) -> bool {
    &&& forall|i: int|
        0 <= i < next_slots.len() ==> exists|j: int|
            0 <= j < obj_versions.len() && #[trigger] next_slots[i] == (
                obj_versions[j].0,
                obj_versions[j].1.next_spec(),
            )
    &&& forall|j: int|
        0 <= j < obj_versions.len() && #[trigger] obj_versions[j].0 == obj_versions[j].0 ==> exists|
            i: int,
        |
            0 <= i < next_slots.len() && #[trigger] next_slots[i] == (
                obj_versions[j].0,
                obj_versions[j].1.next_spec(),
            )
}

pub proof fn lemma_prior_slot_seq_push(prefix: Seq<(ObjId, SeqNum)>, slot: (ObjId, SeqNum))
    ensures
        prior_slot_seq(prefix.push(slot)) == if slot.1.value > INITIAL_VERSION {
            prior_slot_seq(prefix).push(slot)
        } else {
            prior_slot_seq(prefix)
        },
{
    let extended = prefix.push(slot);
    assert(extended.len() > 0);
    assert(extended.take(extended.len() - 1) =~= prefix);
    assert(extended[extended.len() - 1] == slot);
}

pub proof fn lemma_next_slot_seq_push(prefix: Seq<(ObjId, SeqNum)>, slot: (ObjId, SeqNum))
    requires
        slot.1.value < u64::MAX,
    ensures
        next_slot_seq(prefix.push(slot)) == next_slot_seq(prefix).push(
            (slot.0, slot.1.next_spec()),
        ),
{
    let extended = prefix.push(slot);
    assert(extended.len() > 0);
    assert(extended.take(extended.len() - 1) =~= prefix);
    assert(extended[extended.len() - 1] == slot);
}

pub proof fn lemma_next_slot_seq_indexes(obj_versions: Seq<(ObjId, SeqNum)>)
    requires
        forall|i: int| 0 <= i < obj_versions.len() ==> obj_versions[i].1.value < u64::MAX,
    ensures
        next_slot_seq(obj_versions).len() == obj_versions.len(),
        forall|i: int|
            0 <= i < obj_versions.len() ==> next_slot_seq(obj_versions)[i] == (
                obj_versions[i].0,
                obj_versions[i].1.next_spec(),
            ),
    decreases obj_versions.len(),
{
    if obj_versions.len() == 0 {
    } else {
        let prefix = obj_versions.take(obj_versions.len() - 1);
        let last = obj_versions[obj_versions.len() - 1];
        lemma_next_slot_seq_indexes(prefix);
        lemma_next_slot_seq_push(prefix, last);
        assert(obj_versions =~= prefix.push(last));
        assert(next_slot_seq(obj_versions) == next_slot_seq(prefix).push(
            (last.0, last.1.next_spec()),
        ));
        assert(next_slot_seq(obj_versions).len() == next_slot_seq(prefix).len() + 1);
        assert(next_slot_seq(prefix).len() == prefix.len());
        assert(prefix.len() + 1 == obj_versions.len());
        assert forall|i: int| 0 <= i < obj_versions.len() implies next_slot_seq(obj_versions)[i]
            == (obj_versions[i].0, obj_versions[i].1.next_spec()) by {
            if i == obj_versions.len() - 1 {
                assert(obj_versions[i] == last);
                assert(next_slot_seq(obj_versions)[i] == (last.0, last.1.next_spec()));
            } else {
                assert(0 <= i < prefix.len());
                assert(obj_versions[i] == prefix[i]);
                assert(next_slot_seq(obj_versions)[i] == next_slot_seq(prefix)[i]);
            }
        }
    }
}

pub proof fn lemma_prior_slot_seq_matches_obj_versions(obj_versions: Seq<(ObjId, SeqNum)>)
    requires
        unique_obj_ids(obj_versions),
    ensures
        prior_slots_match_obj_versions(prior_slot_seq(obj_versions), obj_versions),
    decreases obj_versions.len(),
{
    if obj_versions.len() == 0 {
    } else {
        let prefix = obj_versions.take(obj_versions.len() - 1);
        let last = obj_versions[obj_versions.len() - 1];
        lemma_prior_slot_seq_matches_obj_versions(prefix);
        lemma_prior_slot_seq_push(prefix, last);
        assert(obj_versions =~= prefix.push(last));

        assert forall|i: int|
            #![trigger prior_slot_seq(obj_versions)[i]]
            0 <= i < prior_slot_seq(obj_versions).len() implies exists|j: int|
            0 <= j < obj_versions.len() && prior_slot_seq(obj_versions)[i] == obj_versions[j]
                && prior_slot_seq(obj_versions)[i].1.value > INITIAL_VERSION by {
            if last.1.value > INITIAL_VERSION && i == prior_slot_seq(prefix).len() {
                assert(prior_slot_seq(obj_versions)[i] == last);
                assert(obj_versions[obj_versions.len() - 1] == last);
            } else {
                assert(i < prior_slot_seq(prefix).len());
                let j = choose|j: int|
                    0 <= j < prefix.len() && prior_slot_seq(prefix)[i] == prefix[j]
                        && prior_slot_seq(prefix)[i].1.value > INITIAL_VERSION;
                assert(j < obj_versions.len());
                assert(prefix[j] == obj_versions[j]);
                assert(prior_slot_seq(obj_versions)[i] == prior_slot_seq(prefix)[i]);
            }
        }

        assert forall|j: int|
            #![trigger obj_versions[j]]
            0 <= j < obj_versions.len() && obj_versions[j].1.value > INITIAL_VERSION implies exists|
            i: int,
        |
            0 <= i < prior_slot_seq(obj_versions).len() && prior_slot_seq(obj_versions)[i]
                == obj_versions[j] by {
            if j == obj_versions.len() - 1 {
                assert(last.1.value > INITIAL_VERSION);
                let i = prior_slot_seq(prefix).len() as int;
                assert(i < prior_slot_seq(obj_versions).len());
                assert(prior_slot_seq(obj_versions)[i] == last);
                assert(obj_versions[j] == last);
            } else {
                let i = choose|i: int|
                    0 <= i < prior_slot_seq(prefix).len() && prior_slot_seq(prefix)[i] == prefix[j];
                assert(i < prior_slot_seq(obj_versions).len());
                assert(prefix[j] == obj_versions[j]);
                assert(prior_slot_seq(obj_versions)[i] == prior_slot_seq(prefix)[i]);
            }
        }
    }
}

pub proof fn lemma_next_slot_seq_matches_obj_versions(obj_versions: Seq<(ObjId, SeqNum)>)
    requires
        forall|i: int| 0 <= i < obj_versions.len() ==> obj_versions[i].1.value < u64::MAX,
    ensures
        next_slots_match_obj_versions(next_slot_seq(obj_versions), obj_versions),
{
    lemma_next_slot_seq_indexes(obj_versions);
    assert forall|i: int|
        #![trigger next_slot_seq(obj_versions)[i]]
        0 <= i < next_slot_seq(obj_versions).len() implies exists|j: int|
        0 <= j < obj_versions.len() && next_slot_seq(obj_versions)[i] == (
            obj_versions[j].0,
            obj_versions[j].1.next_spec(),
        ) by {
        assert(0 <= i < obj_versions.len());
        let j = i;
        assert(next_slot_seq(obj_versions)[i] == (
            obj_versions[j].0,
            obj_versions[j].1.next_spec(),
        ));
    }

    assert forall|j: int| #![trigger obj_versions[j]] 0 <= j < obj_versions.len() implies exists|
        i: int,
    |
        0 <= i < next_slot_seq(obj_versions).len() && next_slot_seq(obj_versions)[i] == (
            obj_versions[j].0,
            obj_versions[j].1.next_spec(),
        ) by {
        let i = j;
        assert(i < next_slot_seq(obj_versions).len());
        assert(next_slot_seq(obj_versions)[i] == (
            obj_versions[j].0,
            obj_versions[j].1.next_spec(),
        ));
    }
}

/// A sync-rt specific wrapper around the ghost dep-controller registration.
///
/// This is the first step toward a proof-carrying `SyncVdc` boundary: it makes
/// the write-set semantics of `obj_versions` explicit in the proof world,
/// instead of re-deriving them ad hoc from comments on the exec code.
pub tracked struct SyncRtRegistration {
    pub tracked permit: Permit,
    pub tracked controller: DepController,
}

impl SyncVdcState {
    /// The tracked controller view corresponding to this sync-rt state token.
    pub open spec fn controller(self) -> DepController {
        DepController { registered: self.registered }
    }
}

/// Sync-rt-specific runtime consistency assumption:
/// the first occurrence of each object in `obj_versions` matches the
/// controller's registered prior version for that object.
pub open spec fn obj_versions_match_registered(
    ctrl: DepController,
    obj_versions: Seq<(ObjId, SeqNum)>,
) -> bool {
    forall|obj: ObjId|
        obj_versions_write_set(obj_versions).contains(obj) ==> first_occurrence_map(
            obj_versions,
        )[obj] == registered_version(ctrl, obj)
}

/// The permit deps exactly match sync-rt's first-occurrence dedup view.
pub open spec fn permit_matches_first_occurrence(
    permit: Permit,
    obj_versions: Seq<(ObjId, SeqNum)>,
) -> bool {
    &&& forall|obj: ObjId|
        obj_versions_write_set(obj_versions).contains(obj) ==> permit.deps.contains_key(obj)
            && permit.deps[obj] == first_occurrence_map(obj_versions)[obj]
    &&& forall|obj: ObjId|
        permit.deps.contains_key(obj) ==> obj_versions_write_set(obj_versions).contains(obj)
}

/// The ghost meaning of one waited dependency slot.
pub ghost struct WaitWitness {
    pub ghost obj: ObjId,
    pub ghost ver: SeqNum,
}

/// The ghost meaning of one post-commit signal slot.
pub ghost struct SignalObligation {
    pub ghost obj: ObjId,
    pub ghost next_ver: SeqNum,
}

/// Proof-carrying sync-rt registration result.
///
/// `registration` is the existing permit/controller pair. The two ghost maps
/// bundle the local wait and post-commit signal meanings derived from that
/// permit, keyed by object ID.
pub tracked struct SyncRtRegistrationWitness {
    pub tracked registration: SyncRtRegistration,
    pub ghost wait_witnesses: Map<ObjId, WaitWitness>,
    pub ghost signal_obligations: Map<ObjId, SignalObligation>,
}

/// Copyable wait-side witness batch derived from one registration witness.
///
/// This is the worker-facing ghost payload for the exec wait loop. It contains
/// only the local per-object wait meanings, so it can be threaded into the
/// submitted closure without moving the full registration witness out of the
/// returned `SpawnedTask`.
pub tracked struct SyncRtWaitWitnessBatch {
    pub ghost wait_witnesses: Map<ObjId, WaitWitness>,
}

/// Copyable signal-side witness batch derived from one registration witness.
///
/// This is the worker-facing ghost payload for the exec notify loop. It fixes
/// the meaning of the successor handles at registration time while leaving the
/// full registration witness available to the caller.
pub tracked struct SyncRtSignalWitnessBatch {
    pub ghost writes: Set<ObjId>,
    pub ghost signal_obligations: Map<ObjId, SignalObligation>,
}

/// The prior slot list matches the local wait-witness map object-for-object.
pub open spec fn wait_slots_match_batch(
    prior_slots: Seq<(ObjId, SeqNum)>,
    wait_witnesses: Map<ObjId, WaitWitness>,
) -> bool {
    &&& forall|i: int|
        0 <= i < prior_slots.len() ==> wait_witnesses.contains_key(prior_slots[i].0)
            && wait_witnesses[prior_slots[i].0].obj == prior_slots[i].0
            && wait_witnesses[prior_slots[i].0].ver == prior_slots[i].1
    &&& forall|obj: ObjId|
        wait_witnesses.contains_key(obj) ==> exists|i: int|
            0 <= i < prior_slots.len() && prior_slots[i].0 == obj && prior_slots[i].1
                == wait_witnesses[obj].ver
}

/// The successor slot list matches the local signal-obligation map
/// object-for-object.
pub open spec fn signal_slots_match_batch(
    next_slots: Seq<(ObjId, SeqNum)>,
    signal_obligations: Map<ObjId, SignalObligation>,
) -> bool {
    &&& forall|i: int|
        0 <= i < next_slots.len() ==> signal_obligations.contains_key(next_slots[i].0)
            && signal_obligations[next_slots[i].0].obj == next_slots[i].0
            && signal_obligations[next_slots[i].0].next_ver == next_slots[i].1
    &&& forall|obj: ObjId|
        signal_obligations.contains_key(obj) ==> exists|i: int|
            0 <= i < next_slots.len() && next_slots[i].0 == obj && next_slots[i].1
                == signal_obligations[obj].next_ver
}

/// The bundled wait-witness map exactly matches the permit dependencies whose
/// versions are above `INITIAL_VERSION` and therefore require runtime waiting.
pub open spec fn wait_witnesses_match_permit(
    wait_witnesses: Map<ObjId, WaitWitness>,
    permit: Permit,
) -> bool {
    &&& forall|obj: ObjId|
        wait_witnesses.dom().contains(obj) <==> permit.deps.contains_key(obj)
            && permit.deps[obj].value > INITIAL_VERSION
    &&& forall|obj: ObjId|
        wait_witnesses.dom().contains(obj) ==> wait_witnesses[obj].obj == obj
            && wait_witnesses[obj].ver == permit.deps[obj]
}

/// The bundled signal-obligation map exactly matches the written objects and
/// records the successor slot version implied by the permit deps.
pub open spec fn signal_obligations_match_permit(
    signal_obligations: Map<ObjId, SignalObligation>,
    permit: Permit,
) -> bool {
    &&& signal_obligations.dom() =~= permit.writes
    &&& forall|obj: ObjId|
        signal_obligations.dom().contains(obj) ==> permit.deps.contains_key(obj)
            && signal_obligations[obj].obj == obj && signal_obligations[obj].next_ver
            == permit.deps[obj].next_spec()
}

/// Extract the worker-facing wait witness batch from one registration witness.
pub proof fn wait_batch_from_registration(reg: &SyncRtRegistrationWitness) -> (tracked batch:
    SyncRtWaitWitnessBatch)
    requires
        wait_witnesses_match_permit(reg.wait_witnesses, reg.registration.permit),
    ensures
        batch.wait_witnesses == reg.wait_witnesses,
        wait_witnesses_match_permit(batch.wait_witnesses, reg.registration.permit),
{
    let ghost wait_witnesses = reg.wait_witnesses;
    let tracked batch = SyncRtWaitWitnessBatch { wait_witnesses: wait_witnesses };
    assert(wait_witnesses_match_permit(batch.wait_witnesses, reg.registration.permit));
    batch
}

/// Extract the worker-facing signal witness batch from one registration witness.
pub proof fn signal_batch_from_registration(reg: &SyncRtRegistrationWitness) -> (tracked batch:
    SyncRtSignalWitnessBatch)
    requires
        signal_obligations_match_permit(reg.signal_obligations, reg.registration.permit),
    ensures
        batch.writes == reg.registration.permit.writes,
        batch.signal_obligations == reg.signal_obligations,
        signal_obligations_match_permit(batch.signal_obligations, reg.registration.permit),
{
    let ghost writes = reg.registration.permit.writes;
    let ghost signal_obligations = reg.signal_obligations;
    let tracked batch = SyncRtSignalWitnessBatch {
        writes: writes,
        signal_obligations: signal_obligations,
    };
    assert(signal_obligations_match_permit(batch.signal_obligations, reg.registration.permit));
    batch
}

/// Lift sync-rt's prior-slot sequence to the local wait batch produced by one
/// registration.
pub proof fn lemma_prior_slots_match_wait_batch(
    obj_versions: Seq<(ObjId, SeqNum)>,
    prior_slots: Seq<(ObjId, SeqNum)>,
    permit: Permit,
    wait_witnesses: Map<ObjId, WaitWitness>,
)
    requires
        unique_obj_ids(obj_versions),
        prior_slots_match_obj_versions(prior_slots, obj_versions),
        permit_matches_first_occurrence(permit, obj_versions),
        wait_witnesses_match_permit(wait_witnesses, permit),
    ensures
        wait_slots_match_batch(prior_slots, wait_witnesses),
{
    assert forall|i: int| 0 <= i < prior_slots.len() implies wait_witnesses.contains_key(
        prior_slots[i].0,
    ) && wait_witnesses[prior_slots[i].0].obj == prior_slots[i].0
        && wait_witnesses[prior_slots[i].0].ver == prior_slots[i].1 by {
        let slot = prior_slots[i];
        let obj = slot.0;
        let seq = slot.1;
        let j = choose|j: int|
            0 <= j < obj_versions.len() && slot == obj_versions[j] && seq.value > INITIAL_VERSION;
        assert(obj_versions_write_set(obj_versions).contains(obj));
        assert(first_occurrence_map(obj_versions).contains_key(obj));
        assert(first_occurrence_map(obj_versions)[obj] == seq) by {
            assert(obj_versions[j].0 == obj);
            assert(obj_versions[j].1 == seq);
            assert(first_occurrence_map(obj_versions)[obj] == first_seq_for_obj(obj_versions, obj));
            assert(first_seq_for_obj(obj_versions, obj) == seq);
        }
        assert(permit.deps.contains_key(obj));
        assert(permit.deps[obj] == seq);
        assert(wait_witnesses.contains_key(obj));
        assert(wait_witnesses[obj].obj == obj);
        assert(wait_witnesses[obj].ver == permit.deps[obj]);
    }
    assert forall|obj: ObjId| wait_witnesses.contains_key(obj) implies exists|i: int|
        0 <= i < prior_slots.len() && prior_slots[i].0 == obj && prior_slots[i].1
            == wait_witnesses[obj].ver by {
        assert(permit.deps.contains_key(obj));
        assert(permit.deps[obj].value > INITIAL_VERSION);
        assert(obj_versions_write_set(obj_versions).contains(obj));
        let j = choose|j: int| 0 <= j < obj_versions.len() && obj_versions[j].0 == obj;
        assert(first_occurrence_map(obj_versions)[obj] == obj_versions[j].1) by {
            assert(first_occurrence_map(obj_versions)[obj] == first_seq_for_obj(obj_versions, obj));
            assert(first_seq_for_obj(obj_versions, obj) == obj_versions[j].1);
        }
        assert(obj_versions[j].1.value > INITIAL_VERSION);
        let i = choose|i: int| 0 <= i < prior_slots.len() && prior_slots[i] == obj_versions[j];
        assert(prior_slots[i].0 == obj);
        assert(prior_slots[i].1 == wait_witnesses[obj].ver);
    }
}

/// Lift sync-rt's successor-slot sequence to the local signal batch produced by
/// one registration.
pub proof fn lemma_next_slots_match_signal_batch(
    obj_versions: Seq<(ObjId, SeqNum)>,
    next_slots: Seq<(ObjId, SeqNum)>,
    permit: Permit,
    signal_obligations: Map<ObjId, SignalObligation>,
)
    requires
        unique_obj_ids(obj_versions),
        forall|i: int| 0 <= i < obj_versions.len() ==> obj_versions[i].1.value < u64::MAX,
        next_slots_match_obj_versions(next_slots, obj_versions),
        permit.writes == obj_versions_write_set(obj_versions),
        permit_matches_first_occurrence(permit, obj_versions),
        signal_obligations_match_permit(signal_obligations, permit),
    ensures
        signal_slots_match_batch(next_slots, signal_obligations),
{
    assert forall|i: int| 0 <= i < next_slots.len() implies signal_obligations.contains_key(
        next_slots[i].0,
    ) && signal_obligations[next_slots[i].0].obj == next_slots[i].0
        && signal_obligations[next_slots[i].0].next_ver == next_slots[i].1 by {
        let slot = next_slots[i];
        let obj = slot.0;
        let j = choose|j: int|
            0 <= j < obj_versions.len() && slot == (
                obj_versions[j].0,
                obj_versions[j].1.next_spec(),
            );
        assert(obj_versions_write_set(obj_versions).contains(obj));
        assert(first_occurrence_map(obj_versions).contains_key(obj));
        assert(first_occurrence_map(obj_versions)[obj] == obj_versions[j].1);
        assert(permit.deps.contains_key(obj));
        assert(signal_obligations.contains_key(obj));
        assert(signal_obligations[obj].obj == obj);
        assert(signal_obligations[obj].next_ver == permit.deps[obj].next_spec());
        assert(permit.deps[obj] == first_occurrence_map(obj_versions)[obj]);
        assert(signal_obligations[obj].next_ver == slot.1);
    }
    assert forall|obj: ObjId| signal_obligations.contains_key(obj) implies exists|i: int|
        0 <= i < next_slots.len() && next_slots[i].0 == obj && next_slots[i].1
            == signal_obligations[obj].next_ver by {
        assert(permit.writes.contains(obj));
        assert(permit.deps.contains_key(obj));
        assert(obj_versions_write_set(obj_versions).contains(obj));
        let j = choose|j: int| 0 <= j < obj_versions.len() && obj_versions[j].0 == obj;
        let i = choose|i: int|
            0 <= i < next_slots.len() && next_slots[i] == (
                obj_versions[j].0,
                obj_versions[j].1.next_spec(),
            );
        assert(first_occurrence_map(obj_versions)[obj] == obj_versions[j].1);
        assert(signal_obligations[obj].next_ver == permit.deps[obj].next_spec());
        assert(permit.deps[obj] == first_occurrence_map(obj_versions)[obj]);
        assert(next_slots[i].0 == obj);
        assert(next_slots[i].1 == signal_obligations[obj].next_ver);
    }
}

/// Bundle the local wait and signal evidence induced by one sync-rt permit.
pub proof fn registration_witnesses_from_registration(
    tracked reg: SyncRtRegistration,
) -> (tracked witness: SyncRtRegistrationWitness)
    requires
        forall|obj: ObjId|
            reg.permit.writes.contains(obj) ==> reg.permit.deps.contains_key(obj)
                && reg.permit.deps[obj].value < u64::MAX,
    ensures
        witness.registration.permit == reg.permit,
        witness.registration.controller == reg.controller,
        wait_witnesses_match_permit(witness.wait_witnesses, witness.registration.permit),
        signal_obligations_match_permit(witness.signal_obligations, witness.registration.permit),
{
    let tracked SyncRtRegistration { permit, controller } = reg;
    let ghost wait_witnesses = Map::new(
        |obj: ObjId| permit.deps.contains_key(obj) && permit.deps[obj].value > INITIAL_VERSION,
        |obj: ObjId| WaitWitness { obj: obj, ver: permit.deps[obj] },
    );
    let ghost signal_obligations = Map::new(
        |obj: ObjId| permit.writes.contains(obj),
        |obj: ObjId| SignalObligation { obj: obj, next_ver: permit.deps[obj].next_spec() },
    );

    let tracked witness = SyncRtRegistrationWitness {
        registration: SyncRtRegistration { permit: permit, controller: controller },
        wait_witnesses: wait_witnesses,
        signal_obligations: signal_obligations,
    };

    assert(wait_witnesses_match_permit(witness.wait_witnesses, witness.registration.permit));
    assert(signal_obligations_match_permit(
        witness.signal_obligations,
        witness.registration.permit,
    ));
    witness
}

pub proof fn register_task_model(
    task_id: TaskId,
    obj_versions: Seq<(ObjId, SeqNum)>,
    tracked ctrl: DepController,
    tracked dep_state: &DepState,
) -> (tracked reg: SyncRtRegistration)
    requires
        forall|obj: ObjId|
            obj_versions_write_set(obj_versions).contains(obj) && ctrl.registered.contains_key(obj)
                ==> ctrl.registered[obj].value < u64::MAX,
        controller_inv(ctrl, *dep_state),
    ensures
        reg.permit.task_id == task_id,
        reg.permit.writes == obj_versions_write_set(obj_versions),
        forall|obj: ObjId|
            obj_versions_write_set(obj_versions).contains(obj) ==> reg.permit.deps.contains_key(obj)
                && reg.permit.deps[obj] == registered_version(ctrl, obj),
        forall|obj: ObjId|
            reg.permit.deps.contains_key(obj) ==> obj_versions_write_set(obj_versions).contains(
                obj,
            ),
        forall|obj: ObjId|
            obj_versions_write_set(obj_versions).contains(obj)
                ==> reg.controller.registered.contains_key(obj)
                && reg.controller.registered[obj].value == registered_version(ctrl, obj).value + 1,
        obj_versions_match_registered(ctrl, obj_versions) ==> permit_matches_first_occurrence(
            reg.permit,
            obj_versions,
        ),
        controller_inv(reg.controller, *dep_state),
{
    let ghost writes = obj_versions_write_set(obj_versions);
    let tracked registration = register_task(ctrl, task_id, writes, dep_state);
    let tracked Registration { permit, controller } = registration;
    assert(obj_versions_match_registered(ctrl, obj_versions) ==> permit_matches_first_occurrence(
        permit,
        obj_versions,
    )) by {
        if obj_versions_match_registered(ctrl, obj_versions) {
            assert forall|obj: ObjId|
                obj_versions_write_set(obj_versions).contains(obj) implies permit.deps.contains_key(
                obj,
            ) && permit.deps[obj] == first_occurrence_map(obj_versions)[obj] by {
                assert(permit.deps.contains_key(obj));
                assert(permit.deps[obj] == registered_version(ctrl, obj));
                assert(first_occurrence_map(obj_versions).contains_key(obj));
                assert(first_occurrence_map(obj_versions)[obj] == registered_version(ctrl, obj));
            }
            assert forall|obj: ObjId| permit.deps.contains_key(obj) implies obj_versions_write_set(
                obj_versions,
            ).contains(obj) by {
                assert(writes.contains(obj));
            }
        }
    }
    SyncRtRegistration { permit: permit, controller: controller }
}

/// Sync-rt registration that immediately bundles the local wait and signal
/// ghost evidence derived from the returned permit.
pub proof fn register_task_model_with_witnesses(
    task_id: TaskId,
    obj_versions: Seq<(ObjId, SeqNum)>,
    tracked ctrl: DepController,
    tracked dep_state: &DepState,
) -> (tracked witness: SyncRtRegistrationWitness)
    requires
        forall|obj: ObjId|
            obj_versions_write_set(obj_versions).contains(obj) && ctrl.registered.contains_key(obj)
                ==> ctrl.registered[obj].value < u64::MAX,
        controller_inv(ctrl, *dep_state),
    ensures
        witness.registration.permit.task_id == task_id,
        witness.registration.permit.writes == obj_versions_write_set(obj_versions),
        forall|obj: ObjId|
            obj_versions_write_set(obj_versions).contains(obj)
                ==> witness.registration.permit.deps.contains_key(obj)
                && witness.registration.permit.deps[obj] == registered_version(ctrl, obj),
        forall|obj: ObjId|
            witness.registration.permit.deps.contains_key(obj) ==> obj_versions_write_set(
                obj_versions,
            ).contains(obj),
        forall|obj: ObjId|
            obj_versions_write_set(obj_versions).contains(obj)
                ==> witness.registration.controller.registered.contains_key(obj)
                && witness.registration.controller.registered[obj].value == registered_version(
                ctrl,
                obj,
            ).value + 1,
        obj_versions_match_registered(ctrl, obj_versions) ==> permit_matches_first_occurrence(
            witness.registration.permit,
            obj_versions,
        ),
        wait_witnesses_match_permit(witness.wait_witnesses, witness.registration.permit),
        signal_obligations_match_permit(witness.signal_obligations, witness.registration.permit),
        controller_inv(witness.registration.controller, *dep_state),
{
    let tracked reg = register_task_model(task_id, obj_versions, ctrl, dep_state);
    assert forall|obj: ObjId| reg.permit.writes.contains(obj) implies reg.permit.deps.contains_key(
        obj,
    ) && reg.permit.deps[obj].value < u64::MAX by {
        assert(obj_versions_write_set(obj_versions).contains(obj));
        assert(reg.permit.deps.contains_key(obj));
        assert(reg.permit.deps[obj] == registered_version(ctrl, obj));
        if ctrl.registered.contains_key(obj) {
            assert(registered_version(ctrl, obj) == ctrl.registered[obj]);
            assert(ctrl.registered[obj].value < u64::MAX);
        } else {
            assert(registered_version(ctrl, obj).value == INITIAL_VERSION);
        }
    }
    registration_witnesses_from_registration(reg)
}

/// Proof-side registration wrapper starting from a `SyncVdc`-style registered view.
pub proof fn register_task_model_from_registered_view(
    task_id: TaskId,
    obj_versions: Seq<(ObjId, SeqNum)>,
    registered_view: Map<ObjId, SeqNum>,
    tracked dep_state: &DepState,
) -> (tracked reg: SyncRtRegistration)
    requires
        forall|obj: ObjId|
            obj_versions_write_set(obj_versions).contains(obj) && registered_view.contains_key(obj)
                ==> registered_view[obj].value < u64::MAX,
        controller_inv(DepController { registered: registered_view }, *dep_state),
    ensures
        reg.permit.task_id == task_id,
        reg.permit.writes == obj_versions_write_set(obj_versions),
        forall|obj: ObjId|
            obj_versions_write_set(obj_versions).contains(obj) ==> reg.permit.deps.contains_key(obj)
                && reg.permit.deps[obj] == registered_version_from_view(registered_view, obj),
        forall|obj: ObjId|
            reg.permit.deps.contains_key(obj) ==> obj_versions_write_set(obj_versions).contains(
                obj,
            ),
        forall|obj: ObjId|
            obj_versions_write_set(obj_versions).contains(obj)
                ==> reg.controller.registered.contains_key(obj)
                && reg.controller.registered[obj].value == registered_version_from_view(
                registered_view,
                obj,
            ).value + 1,
        obj_versions_match_registered_view(registered_view, obj_versions)
            ==> permit_matches_first_occurrence(reg.permit, obj_versions),
        controller_inv(reg.controller, *dep_state),
{
    let tracked ctrl = DepController { registered: registered_view };
    let tracked reg = register_task_model(task_id, obj_versions, ctrl, dep_state);
    assert(obj_versions_match_registered_view(registered_view, obj_versions)
        ==> permit_matches_first_occurrence(reg.permit, obj_versions)) by {
        if obj_versions_match_registered_view(registered_view, obj_versions) {
            assert(obj_versions_match_registered(ctrl, obj_versions)) by {
                assert forall|obj: ObjId|
                    obj_versions_write_set(obj_versions).contains(obj) implies first_occurrence_map(
                    obj_versions,
                )[obj] == registered_version(ctrl, obj) by {
                    assert(first_occurrence_map(obj_versions).contains_key(obj));
                    if registered_view.contains_key(obj) {
                        assert(registered_version(ctrl, obj) == registered_view[obj]);
                    } else {
                        assert(registered_version(ctrl, obj).value == INITIAL_VERSION);
                    }
                    assert(registered_version(ctrl, obj) == registered_version_from_view(
                        registered_view,
                        obj,
                    ));
                }
            }
            assert(permit_matches_first_occurrence(reg.permit, obj_versions));
        }
    }
    reg
}

/// Proof-side registration wrapper from a registered-view snapshot that also
/// bundles the local wait and signal meanings induced by the returned permit.
pub proof fn register_task_model_from_registered_view_with_witnesses(
    task_id: TaskId,
    obj_versions: Seq<(ObjId, SeqNum)>,
    registered_view: Map<ObjId, SeqNum>,
    tracked dep_state: &DepState,
) -> (tracked witness: SyncRtRegistrationWitness)
    requires
        forall|obj: ObjId|
            obj_versions_write_set(obj_versions).contains(obj) && registered_view.contains_key(obj)
                ==> registered_view[obj].value < u64::MAX,
        controller_inv(DepController { registered: registered_view }, *dep_state),
    ensures
        witness.registration.permit.task_id == task_id,
        witness.registration.permit.writes == obj_versions_write_set(obj_versions),
        forall|obj: ObjId|
            obj_versions_write_set(obj_versions).contains(obj)
                ==> witness.registration.permit.deps.contains_key(obj)
                && witness.registration.permit.deps[obj] == registered_version_from_view(
                registered_view,
                obj,
            ),
        forall|obj: ObjId|
            witness.registration.permit.deps.contains_key(obj) ==> obj_versions_write_set(
                obj_versions,
            ).contains(obj),
        forall|obj: ObjId|
            obj_versions_write_set(obj_versions).contains(obj)
                ==> witness.registration.controller.registered.contains_key(obj)
                && witness.registration.controller.registered[obj].value
                == registered_version_from_view(registered_view, obj).value + 1,
        obj_versions_match_registered_view(registered_view, obj_versions)
            ==> permit_matches_first_occurrence(witness.registration.permit, obj_versions),
        wait_witnesses_match_permit(witness.wait_witnesses, witness.registration.permit),
        signal_obligations_match_permit(witness.signal_obligations, witness.registration.permit),
        controller_inv(witness.registration.controller, *dep_state),
{
    let tracked reg = register_task_model_from_registered_view(
        task_id,
        obj_versions,
        registered_view,
        dep_state,
    );
    assert forall|obj: ObjId| reg.permit.writes.contains(obj) implies reg.permit.deps.contains_key(
        obj,
    ) && reg.permit.deps[obj].value < u64::MAX by {
        assert(obj_versions_write_set(obj_versions).contains(obj));
        assert(reg.permit.deps.contains_key(obj));
        assert(reg.permit.deps[obj] == registered_version_from_view(registered_view, obj));
        if registered_view.contains_key(obj) {
            assert(registered_version_from_view(registered_view, obj) == registered_view[obj]);
            assert(registered_view[obj].value < u64::MAX);
        } else {
            assert(registered_version_from_view(registered_view, obj).value == INITIAL_VERSION);
        }
    }
    registration_witnesses_from_registration(reg)
}

/// Proof-side registration step that updates the tracked `SyncVdcState`.
pub proof fn register_task_model_from_vdc_state(
    task_id: TaskId,
    obj_versions: Seq<(ObjId, SeqNum)>,
    tracked state: &mut SyncVdcState,
    tracked dep_state: &DepState,
) -> (tracked reg: SyncRtRegistration)
    requires
        old(state).allocated_task_ids.contains(task_id),
        forall|obj: ObjId|
            obj_versions_write_set(obj_versions).contains(obj) && old(
                state,
            ).registered.contains_key(obj) ==> old(state).registered[obj].value < u64::MAX,
        controller_inv(DepController { registered: old(state).registered }, *dep_state),
        obj_versions_match_registered_view(old(state).registered, obj_versions),
    ensures
        state.registered == reg.controller.registered,
        state.allocated_task_ids == old(state).allocated_task_ids,
        reg.permit.task_id == task_id,
        reg.permit.writes == obj_versions_write_set(obj_versions),
        forall|obj: ObjId|
            obj_versions_write_set(obj_versions).contains(obj) ==> reg.permit.deps.contains_key(obj)
                && reg.permit.deps[obj] == registered_version_from_view(old(state).registered, obj),
        forall|obj: ObjId|
            reg.permit.deps.contains_key(obj) ==> obj_versions_write_set(obj_versions).contains(
                obj,
            ),
        forall|obj: ObjId|
            obj_versions_write_set(obj_versions).contains(obj)
                ==> reg.controller.registered.contains_key(obj)
                && reg.controller.registered[obj].value == registered_version_from_view(
                old(state).registered,
                obj,
            ).value + 1,
        obj_versions_match_registered_view(old(state).registered, obj_versions)
            ==> permit_matches_first_occurrence(reg.permit, obj_versions),
        controller_inv(reg.controller, *dep_state),
{
    let tracked reg = register_task_model_from_registered_view(
        task_id,
        obj_versions,
        old(state).registered,
        dep_state,
    );
    *state =
    SyncVdcState {
        registered: reg.controller.registered,
        allocated_task_ids: old(state).allocated_task_ids,
    };
    reg
}

/// Proof-side registration step from `SyncVdcState` that also bundles the
/// local wait and signal meanings implied by the returned permit.
pub proof fn register_task_model_from_vdc_state_with_witnesses(
    task_id: TaskId,
    obj_versions: Seq<(ObjId, SeqNum)>,
    tracked state: &mut SyncVdcState,
    tracked dep_state: &DepState,
) -> (tracked witness: SyncRtRegistrationWitness)
    requires
        old(state).allocated_task_ids.contains(task_id),
        forall|obj: ObjId|
            obj_versions_write_set(obj_versions).contains(obj) && old(
                state,
            ).registered.contains_key(obj) ==> old(state).registered[obj].value < u64::MAX,
        controller_inv(DepController { registered: old(state).registered }, *dep_state),
        obj_versions_match_registered_view(old(state).registered, obj_versions),
    ensures
        state.registered == witness.registration.controller.registered,
        state.allocated_task_ids == old(state).allocated_task_ids,
        witness.registration.permit.task_id == task_id,
        witness.registration.permit.writes == obj_versions_write_set(obj_versions),
        obj_versions_match_registered_view(old(state).registered, obj_versions)
            ==> permit_matches_first_occurrence(witness.registration.permit, obj_versions),
        wait_witnesses_match_permit(witness.wait_witnesses, witness.registration.permit),
        signal_obligations_match_permit(witness.signal_obligations, witness.registration.permit),
        controller_inv(witness.registration.controller, *dep_state),
{
    let ghost registered_before = state.registered;
    let tracked reg = register_task_model_from_vdc_state(task_id, obj_versions, state, dep_state);
    assert forall|obj: ObjId| reg.permit.writes.contains(obj) implies reg.permit.deps.contains_key(
        obj,
    ) && reg.permit.deps[obj].value < u64::MAX by {
        assert(obj_versions_write_set(obj_versions).contains(obj));
        assert(reg.permit.deps.contains_key(obj));
        if registered_before.contains_key(obj) {
            assert(reg.permit.deps[obj] == registered_version_from_view(registered_before, obj));
            assert(registered_version_from_view(registered_before, obj) == registered_before[obj]);
            assert(registered_before[obj].value < u64::MAX);
        } else {
            assert(reg.permit.deps[obj] == registered_version_from_view(registered_before, obj));
            assert(registered_version_from_view(registered_before, obj).value == INITIAL_VERSION);
        }
    }
    registration_witnesses_from_registration(reg)
}

/// The per-object first-occurrence map induced by sync-rt dedup.
pub open spec fn first_occurrence_map(obj_versions: Seq<(ObjId, SeqNum)>) -> Map<ObjId, SeqNum> {
    Map::new(
        |obj: ObjId| obj_versions_write_set(obj_versions).contains(obj),
        |obj: ObjId| first_seq_for_obj(obj_versions, obj),
    )
}

/// Build the local wait witness for one object from sync-rt's first-occurrence
/// dedup model.
pub open spec fn wait_witness_for_obj(obj: ObjId, obj_versions: Seq<(ObjId, SeqNum)>) -> WaitWitness
    recommends
        obj_versions_write_set(obj_versions).contains(obj),
        first_occurrence_map(obj_versions)[obj].value > INITIAL_VERSION,
{
    WaitWitness { obj: obj, ver: first_occurrence_map(obj_versions)[obj] }
}

/// The successor slot version for one object under sync-rt's first-occurrence
/// dedup model.
pub open spec fn signal_version_for_obj(obj: ObjId, obj_versions: Seq<(ObjId, SeqNum)>) -> SeqNum
    recommends
        obj_versions_write_set(obj_versions).contains(obj),
        first_occurrence_map(obj_versions)[obj].value < u64::MAX,
{
    first_occurrence_map(obj_versions)[obj].next_spec()
}

/// Build the post-commit signal obligation for one object from sync-rt's
/// first-occurrence dedup model.
pub open spec fn signal_obligation_for_obj(
    obj: ObjId,
    obj_versions: Seq<(ObjId, SeqNum)>,
) -> SignalObligation
    recommends
        obj_versions_write_set(obj_versions).contains(obj),
        first_occurrence_map(obj_versions)[obj].value < u64::MAX,
{
    SignalObligation { obj: obj, next_ver: signal_version_for_obj(obj, obj_versions) }
}

} // verus!
