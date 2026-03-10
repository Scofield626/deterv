// Copyright (c) Mysten Labs, Inc.
// SPDX-License-Identifier: Apache-2.0
use core::sync::atomic::{AtomicU64, Ordering};
use std::collections::{HashMap, HashSet};
use std::sync::{Arc, RwLock};
use std::vec::Vec;

use super::vdc_model::{
    lemma_next_slot_seq_matches_obj_versions, lemma_next_slot_seq_push,
    lemma_prior_slot_seq_matches_obj_versions, lemma_prior_slot_seq_push, next_slot_seq,
    next_slots_match_obj_versions, obj_versions_match_registered_view, obj_versions_write_set,
    prior_slot_seq, prior_slots_match_obj_versions, registered_view_after_verified_rt_registration,
    unique_obj_ids, TaskSpec,
};
use crate::framework::types::*;
use crate::verified_rt::signal::VerifiedNotify;
use vstd::map::Map;
use vstd::prelude::*;
use vstd::seq::Seq;
use vstd::set::Set;

verus! {

/// Synchronous versioned dependency controller.
///
/// Thread-safe: all interior mutation is guarded by an `RwLock`.
#[verifier::external_body]
pub struct VerifiedVdc {
    map: RwLock<HashMap<(u64, u64), Arc<VerifiedNotify>>>,
    initial_version: u64,
    next_id: AtomicU64,
    #[cfg(debug_assertions)]
    seen_ids: RwLock<HashSet<u64>>,
}

/// Tracked ghost state for one `VerifiedVdc` instance.
///
/// This is the controller-side permission object that lets exec wrappers
/// specify state evolution across interior mutation.
pub tracked struct VerifiedVdcState {
    pub ghost registered: Map<ObjId, SeqNum>,
    pub ghost allocated_task_ids: Set<TaskId>,
}

/// Concrete handle pair returned by one verified-runtime registration.
///
/// Contains only the `Arc<VerifiedNotify>` handles needed at runtime.
/// Slot metadata (prior/next slot vectors) is erased; the ensures on
/// `register_task_bundle_with_state` express handle-to-slot correspondence
/// directly via `prior_slot_seq` / `next_slot_seq`.
pub(crate) struct VerifiedRtExecHandleBundle {
    pub prior_handles: Vec<Arc<VerifiedNotify>>,
    pub next_handles: Vec<Arc<VerifiedNotify>>,
}

impl VerifiedVdc {
    /// Create a new, empty controller.
    #[verifier::external_body]
    pub fn new() -> (result: Self)
        ensures
            result.registered_view() == Map::<ObjId, SeqNum>::empty(),
            result.allocated_task_ids() == Set::<TaskId>::empty(),
            result.well_formed(),
    {
        VerifiedVdc {
            map: RwLock::new(HashMap::new()),
            initial_version: INITIAL_VERSION,
            next_id: AtomicU64::new(0),
            #[cfg(debug_assertions)]
            seen_ids: RwLock::new(HashSet::new()),
        }
    }

    /// Ghost view of the controller's per-object registered versions.
    pub uninterp spec fn registered_view(&self) -> Map<ObjId, SeqNum>;

    /// Ghost view of task IDs returned by `next_task_id_with_state`.
    pub uninterp spec fn allocated_task_ids(&self) -> Set<TaskId>;

    /// Controller well-formedness.
    pub open spec fn well_formed(&self) -> bool {
        forall|obj: ObjId|
            self.registered_view().contains_key(obj) ==> self.registered_view()[obj].value
                >= INITIAL_VERSION
    }

    /// Relation between the exec controller and its tracked ghost state.
    pub open spec fn state_matches(&self, state: VerifiedVdcState) -> bool {
        &&& self.well_formed()
        &&& self.registered_view() == state.registered
        &&& self.allocated_task_ids() == state.allocated_task_ids
    }

    /// Build the initial tracked state for a freshly created controller.
    pub proof fn init_state(&self) -> (tracked state: VerifiedVdcState)
        requires
            self.registered_view() == Map::<ObjId, SeqNum>::empty(),
            self.allocated_task_ids() == Set::<TaskId>::empty(),
            self.well_formed(),
        ensures
            self.state_matches(state),
    {
        VerifiedVdcState { registered: Map::empty(), allocated_task_ids: Set::empty() }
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
    pub fn next_task_id_with_state(&self, Tracked(state): Tracked<&mut VerifiedVdcState>) -> (id:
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
            *state =
            VerifiedVdcState {
                registered: self.registered_view(),
                allocated_task_ids: self.allocated_task_ids(),
            };
        }
        id
    }

    /// Get-or-create a `VerifiedNotify` for the given `(obj, seq)` slot.
    ///
    /// If the slot already has a signal (created by a predecessor), returns it.
    /// Otherwise, creates a fresh signal and inserts it.
    ///
    /// Takes a write lock unconditionally. This is simpler than
    /// read-then-upgrade and sufficient because registrations are short.
    #[verifier::external_body]
    fn get_or_create(&self, obj_id: ObjId, seq_num: SeqNum) -> (result: Arc<VerifiedNotify>)
        ensures
            result.slot() == (obj_id, seq_num),
    {
        let mut guard = self.map.write().unwrap();
        guard.entry((obj_id.id, seq_num.value)).or_insert_with(
            || Arc::new(VerifiedNotify::new(obj_id, seq_num)),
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
            !ignore_prior ==> result.0@ == prior_slot_seq(obj_versions@),
            !ignore_prior ==> prior_slots_match_obj_versions(result.0@, obj_versions@),
            ignore_prior ==> result.0.len() == 0,
            !ignore_next ==> result.1@ == next_slot_seq(obj_versions@),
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

    /// Fused slot computation + handle lookup under a single lock.
    ///
    /// Iterates `obj_versions` once, computing prior/next slots inline and
    /// looking up or creating the corresponding `VerifiedNotify` handles.
    /// No intermediate slot vectors are allocated.
    #[verifier::external_body]
    fn register_handles_primitive(
        &self,
        task_id: u64,
        obj_versions: &Vec<(ObjId, SeqNum)>,
        Ghost(registered_before): Ghost<Map<ObjId, SeqNum>>,
        Ghost(allocated_before): Ghost<Set<TaskId>>,
    ) -> (result: (Vec<Arc<VerifiedNotify>>, Vec<Arc<VerifiedNotify>>))
        requires
            self.registered_view() == registered_before,
            self.allocated_task_ids() == allocated_before,
            unique_obj_ids(obj_versions@),
            forall|i: int| 0 <= i < obj_versions@.len() ==> obj_versions@[i].1.value < u64::MAX,
        ensures
            self.well_formed(),
            registered_view_after_verified_rt_registration(
                registered_before,
                self.registered_view(),
                obj_versions@,
            ),
            self.allocated_task_ids() == allocated_before,
            result.0.len() == prior_slot_seq(obj_versions@).len(),
            result.1.len() == next_slot_seq(obj_versions@).len(),
            forall|i: int|
                0 <= i < result.0.len() ==> result.0[i].slot() == prior_slot_seq(obj_versions@)[i],
            forall|i: int|
                0 <= i < result.1.len() ==> result.1[i].slot() == next_slot_seq(obj_versions@)[i],
    {
        #[cfg(debug_assertions)]
        self.debug_assert_fresh_task_id(task_id);

        let mut prior_handles = Vec::new();
        let mut next_handles = Vec::with_capacity(obj_versions.len());

        let mut guard = self.map.write().unwrap();
        for (obj_id, seq_num) in obj_versions {
            // Prior slot: only for non-initial versions.
            if seq_num.value > INITIAL_VERSION {
                let handle = guard.entry((obj_id.id, seq_num.value)).or_insert_with(
                    || Arc::new(VerifiedNotify::new(*obj_id, *seq_num)),
                ).clone();
                prior_handles.push(handle);
            }
            // Next slot: always (successor version).

            let next_seq = SeqNum { value: seq_num.value + 1 };
            let handle = guard.entry((obj_id.id, next_seq.value)).or_insert_with(
                || Arc::new(VerifiedNotify::new(*obj_id, next_seq)),
            ).clone();
            next_handles.push(handle);
        }

        (prior_handles, next_handles)
    }

    /// Register a normal verified-runtime task and return the concrete slot/handle
    /// bundle used by the worker path.
    pub(crate) fn register_task_bundle_with_state(
        &self,
        task_id: TaskId,
        task_spec: &TaskSpec,
        Tracked(state): Tracked<&mut VerifiedVdcState>,
    ) -> (result: VerifiedRtExecHandleBundle)
        requires
            self.state_matches(*old(state)),
            old(state).allocated_task_ids.contains(task_id),
            task_spec.well_formed(),
            obj_versions_match_registered_view(old(state).registered, task_spec.view()),
            forall|obj: ObjId|
                obj_versions_write_set(task_spec.view()).contains(obj) && old(
                    state,
                ).registered.contains_key(obj) ==> old(state).registered[obj].value < u64::MAX,
        ensures
            self.state_matches(*state),
            state.allocated_task_ids == old(state).allocated_task_ids,
            registered_view_after_verified_rt_registration(
                old(state).registered,
                state.registered,
                task_spec.view(),
            ),
            result.prior_handles.len() == prior_slot_seq(task_spec.view()).len(),
            result.next_handles.len() == next_slot_seq(task_spec.view()).len(),
            forall|i: int|
                0 <= i < result.prior_handles.len() ==> result.prior_handles[i].slot()
                    == prior_slot_seq(task_spec.view())[i],
            forall|i: int|
                0 <= i < result.next_handles.len() ==> result.next_handles[i].slot()
                    == next_slot_seq(task_spec.view())[i],
    {
        let obj_versions = task_spec.as_vec();
        let (prior_handles, next_handles) = self.register_handles_primitive(
            task_id,
            obj_versions,
            Ghost(old(state).registered),
            Ghost(old(state).allocated_task_ids),
        );
        proof {
            *state =
            VerifiedVdcState {
                registered: self.registered_view(),
                allocated_task_ids: self.allocated_task_ids(),
            };
        }
        VerifiedRtExecHandleBundle { prior_handles, next_handles }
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
    /// This cleanup has no ghost-model counterpart. See the module-level
    /// controller correspondence doc for the safety argument.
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
