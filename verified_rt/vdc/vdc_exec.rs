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
use crate::framework::types::*;
use crate::verified_rt::authority_cell::{
    issued_publish_cap, issued_take_cap, lemma_issued_publish_cap_fields,
    lemma_issued_take_cap_fields, lemma_take_cap_extensionality, materialize_issued_publish_cap,
    materialize_issued_take_cap, AuthorityCell, PublishCap, TakeCap,
};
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
/// This is the controller-side permission object that lets exec wrappers
/// specify state evolution across interior mutation.
pub tracked struct TrustedVdcState {
    pub ghost registered: Map<ObjId, SeqNum>,
    pub ghost allocated_task_ids: Set<TaskId>,
    pub tracked pending_take_caps: Map<(ObjId, SeqNum), TakeCap>,
}

/// Concrete cell pair returned by one verified-runtime registration.
///
/// Contains only the `Arc<AuthorityCell>` slots needed at runtime.
/// Slot metadata (prior/next slot vectors) is erased; the ensures on
/// `register_task_bundle_with_state` express handle-to-slot correspondence
/// directly via `prior_slot_seq` / `next_slot_seq`.
pub(crate) struct VerifiedRtExecHandleBundle {
    pub prior_cells: Vec<Arc<AuthorityCell>>,
    pub next_cells: Vec<Arc<AuthorityCell>>,
    pub prior_take_caps: Tracked<Seq<TakeCap>>,
    pub next_publish_caps: Tracked<Seq<PublishCap>>,
}

pub(crate) open spec fn slot_set(slots: Seq<(ObjId, SeqNum)>) -> Set<(ObjId, SeqNum)> {
    Set::new(|slot: (ObjId, SeqNum)| exists|i: int| 0 <= i < slots.len() && slots[i] == slot)
}

pub(crate) open spec fn take_cap_for_slot(
    slot: (ObjId, SeqNum),
    auth_ids: Map<ObjId, int>,
) -> TakeCap
    recommends
        auth_ids.contains_key(slot.0),
{
    issued_take_cap(slot, auth_ids[slot.0])
}

pub(crate) open spec fn publish_cap_for_slot(
    slot: (ObjId, SeqNum),
    auth_ids: Map<ObjId, int>,
) -> PublishCap
    recommends
        auth_ids.contains_key(slot.0),
{
    issued_publish_cap(slot, auth_ids[slot.0])
}

pub(crate) proof fn lemma_take_cap_for_slot_fields(slot: (ObjId, SeqNum), auth_ids: Map<ObjId, int>)
    requires
        auth_ids.contains_key(slot.0),
    ensures
        take_cap_for_slot(slot, auth_ids).slot() == slot,
        take_cap_for_slot(slot, auth_ids).auth_id() == auth_ids[slot.0],
{
    lemma_issued_take_cap_fields(slot, auth_ids[slot.0]);
}

pub(crate) proof fn lemma_publish_cap_for_slot_fields(
    slot: (ObjId, SeqNum),
    auth_ids: Map<ObjId, int>,
)
    requires
        auth_ids.contains_key(slot.0),
    ensures
        publish_cap_for_slot(slot, auth_ids).slot() == slot,
        publish_cap_for_slot(slot, auth_ids).auth_id() == auth_ids[slot.0],
{
    lemma_issued_publish_cap_fields(slot, auth_ids[slot.0]);
}

pub(crate) open spec fn take_cap_seq_for_slots(
    slots: Seq<(ObjId, SeqNum)>,
    auth_ids: Map<ObjId, int>,
) -> Seq<TakeCap>
    recommends
        forall|i: int| #![auto] 0 <= i < slots.len() ==> auth_ids.contains_key(slots[i].0),
    decreases slots.len(),
{
    if slots.len() == 0 {
        Seq::empty()
    } else {
        let prefix = slots.take(slots.len() - 1);
        let last = slots[slots.len() - 1];
        take_cap_seq_for_slots(prefix, auth_ids).push(take_cap_for_slot(last, auth_ids))
    }
}

pub(crate) open spec fn publish_cap_seq_for_slots(
    slots: Seq<(ObjId, SeqNum)>,
    auth_ids: Map<ObjId, int>,
) -> Seq<PublishCap>
    recommends
        forall|i: int| #![auto] 0 <= i < slots.len() ==> auth_ids.contains_key(slots[i].0),
    decreases slots.len(),
{
    if slots.len() == 0 {
        Seq::empty()
    } else {
        let prefix = slots.take(slots.len() - 1);
        let last = slots[slots.len() - 1];
        publish_cap_seq_for_slots(prefix, auth_ids).push(publish_cap_for_slot(last, auth_ids))
    }
}

pub open spec fn pending_take_caps_match_registered(
    registered: Map<ObjId, SeqNum>,
    pending_take_caps: Map<(ObjId, SeqNum), TakeCap>,
    auth_ids: Map<ObjId, int>,
) -> bool {
    &&& forall|obj: ObjId| #[trigger]
        registered.contains_key(obj) ==> auth_ids.contains_key(obj)
            && pending_take_caps.contains_key((obj, registered[obj])) && pending_take_caps[(
            obj,
            registered[obj],
        )].slot() == (obj, registered[obj]) && pending_take_caps[(obj, registered[obj])].auth_id()
            == auth_ids[obj]
    &&& forall|slot: (ObjId, SeqNum)| #[trigger]
        pending_take_caps.contains_key(slot) ==> registered.contains_key(slot.0)
            && registered[slot.0] == slot.1 && auth_ids.contains_key(slot.0)
            && pending_take_caps[slot].slot() == slot && pending_take_caps[slot].auth_id()
            == auth_ids[slot.0]
}

pub(crate) proof fn lemma_pending_take_caps_match_registered_obj(
    registered: Map<ObjId, SeqNum>,
    pending_take_caps: Map<(ObjId, SeqNum), TakeCap>,
    auth_ids: Map<ObjId, int>,
    obj: ObjId,
)
    requires
        pending_take_caps_match_registered(registered, pending_take_caps, auth_ids),
        registered.contains_key(obj),
    ensures
        auth_ids.contains_key(obj),
        pending_take_caps.contains_key((obj, registered[obj])),
        pending_take_caps[(obj, registered[obj])].slot() == (obj, registered[obj]),
        pending_take_caps[(obj, registered[obj])].auth_id() == auth_ids[obj],
{
    assert forall|obj2: ObjId| #![auto] registered.contains_key(obj2) implies auth_ids.contains_key(
        obj2,
    ) && pending_take_caps.contains_key((obj2, registered[obj2])) && pending_take_caps[(
        obj2,
        registered[obj2],
    )].slot() == (obj2, registered[obj2]) && pending_take_caps[(obj2, registered[obj2])].auth_id()
        == auth_ids[obj2] by {}
    assert(auth_ids.contains_key(obj));
    assert(pending_take_caps.contains_key((obj, registered[obj])));
    assert(pending_take_caps[(obj, registered[obj])].slot() == (obj, registered[obj]));
    assert(pending_take_caps[(obj, registered[obj])].auth_id() == auth_ids[obj]);
}

pub(crate) proof fn lemma_pending_take_caps_match_registered_slot(
    registered: Map<ObjId, SeqNum>,
    pending_take_caps: Map<(ObjId, SeqNum), TakeCap>,
    auth_ids: Map<ObjId, int>,
    slot: (ObjId, SeqNum),
)
    requires
        pending_take_caps_match_registered(registered, pending_take_caps, auth_ids),
        pending_take_caps.contains_key(slot),
    ensures
        registered.contains_key(slot.0),
        registered[slot.0] == slot.1,
        auth_ids.contains_key(slot.0),
        pending_take_caps[slot].slot() == slot,
        pending_take_caps[slot].auth_id() == auth_ids[slot.0],
{
    assert forall|slot2: (ObjId, SeqNum)|
        #![auto]
        pending_take_caps.contains_key(slot2) implies registered.contains_key(slot2.0)
        && registered[slot2.0] == slot2.1 && auth_ids.contains_key(slot2.0)
        && pending_take_caps[slot2].slot() == slot2 && pending_take_caps[slot2].auth_id()
        == auth_ids[slot2.0] by {}
    assert(registered.contains_key(slot.0));
    assert(registered[slot.0] == slot.1);
    assert(auth_ids.contains_key(slot.0));
    assert(pending_take_caps[slot].slot() == slot);
    assert(pending_take_caps[slot].auth_id() == auth_ids[slot.0]);
}

pub(crate) proof fn lemma_take_cap_seq_for_slots_len(
    slots: Seq<(ObjId, SeqNum)>,
    auth_ids: Map<ObjId, int>,
)
    requires
        forall|i: int| #![auto] 0 <= i < slots.len() ==> auth_ids.contains_key(slots[i].0),
    ensures
        take_cap_seq_for_slots(slots, auth_ids).len() == slots.len(),
    decreases slots.len(),
{
    if slots.len() == 0 {
        assert(take_cap_seq_for_slots(slots, auth_ids) == Seq::<TakeCap>::empty());
    } else {
        let prefix = slots.take(slots.len() - 1);
        let last = slots[slots.len() - 1];
        assert(take_cap_seq_for_slots(slots, auth_ids) == take_cap_seq_for_slots(
            prefix,
            auth_ids,
        ).push(take_cap_for_slot(last, auth_ids)));
        lemma_take_cap_seq_for_slots_len(prefix, auth_ids);
    }
}

pub(crate) proof fn lemma_take_cap_seq_for_slots_entry(
    slots: Seq<(ObjId, SeqNum)>,
    auth_ids: Map<ObjId, int>,
    i: int,
)
    requires
        0 <= i < slots.len(),
        forall|j: int| #![auto] 0 <= j < slots.len() ==> auth_ids.contains_key(slots[j].0),
    ensures
        i < take_cap_seq_for_slots(slots, auth_ids).len(),
        take_cap_seq_for_slots(slots, auth_ids)[i] == take_cap_for_slot(slots[i], auth_ids),
    decreases slots.len(),
{
    if slots.len() == 0 {
    } else {
        let prefix = slots.take(slots.len() - 1);
        let last = slots[slots.len() - 1];
        assert(take_cap_seq_for_slots(slots, auth_ids) == take_cap_seq_for_slots(
            prefix,
            auth_ids,
        ).push(take_cap_for_slot(last, auth_ids)));
        lemma_take_cap_seq_for_slots_len(prefix, auth_ids);
        if i < prefix.len() {
            lemma_take_cap_seq_for_slots_entry(prefix, auth_ids, i);
            assert(take_cap_seq_for_slots(slots, auth_ids)[i] == take_cap_seq_for_slots(
                prefix,
                auth_ids,
            )[i]);
            assert(prefix[i] == slots[i]);
        } else {
            assert(i == prefix.len() as int);
            assert(take_cap_seq_for_slots(slots, auth_ids)[i] == take_cap_for_slot(last, auth_ids));
            assert(last == slots[i]);
        }
    }
}

pub(crate) proof fn lemma_publish_cap_seq_for_slots_len(
    slots: Seq<(ObjId, SeqNum)>,
    auth_ids: Map<ObjId, int>,
)
    requires
        forall|i: int| #![auto] 0 <= i < slots.len() ==> auth_ids.contains_key(slots[i].0),
    ensures
        publish_cap_seq_for_slots(slots, auth_ids).len() == slots.len(),
    decreases slots.len(),
{
    if slots.len() == 0 {
        assert(publish_cap_seq_for_slots(slots, auth_ids) == Seq::<PublishCap>::empty());
    } else {
        let prefix = slots.take(slots.len() - 1);
        let last = slots[slots.len() - 1];
        assert(publish_cap_seq_for_slots(slots, auth_ids) == publish_cap_seq_for_slots(
            prefix,
            auth_ids,
        ).push(publish_cap_for_slot(last, auth_ids)));
        lemma_publish_cap_seq_for_slots_len(prefix, auth_ids);
    }
}

pub(crate) proof fn lemma_publish_cap_seq_for_slots_entry(
    slots: Seq<(ObjId, SeqNum)>,
    auth_ids: Map<ObjId, int>,
    i: int,
)
    requires
        0 <= i < slots.len(),
        forall|j: int| #![auto] 0 <= j < slots.len() ==> auth_ids.contains_key(slots[j].0),
    ensures
        i < publish_cap_seq_for_slots(slots, auth_ids).len(),
        publish_cap_seq_for_slots(slots, auth_ids)[i] == publish_cap_for_slot(slots[i], auth_ids),
    decreases slots.len(),
{
    if slots.len() == 0 {
    } else {
        let prefix = slots.take(slots.len() - 1);
        let last = slots[slots.len() - 1];
        assert(publish_cap_seq_for_slots(slots, auth_ids) == publish_cap_seq_for_slots(
            prefix,
            auth_ids,
        ).push(publish_cap_for_slot(last, auth_ids)));
        lemma_publish_cap_seq_for_slots_len(prefix, auth_ids);
        if i < prefix.len() {
            lemma_publish_cap_seq_for_slots_entry(prefix, auth_ids, i);
            assert(publish_cap_seq_for_slots(slots, auth_ids)[i] == publish_cap_seq_for_slots(
                prefix,
                auth_ids,
            )[i]);
            assert(prefix[i] == slots[i]);
        } else {
            assert(i == prefix.len() as int);
            assert(publish_cap_seq_for_slots(slots, auth_ids)[i] == publish_cap_for_slot(
                last,
                auth_ids,
            ));
            assert(last == slots[i]);
        }
    }
}

proof fn lemma_prior_slot_seq_contains_entry(obj_versions: Seq<(ObjId, SeqNum)>, i: int)
    requires
        0 <= i < obj_versions.len(),
        obj_versions[i].1.value > INITIAL_VERSION,
    ensures
        slot_set(prior_slot_seq(obj_versions)).contains(obj_versions[i]),
    decreases obj_versions.len(),
{
    if obj_versions.len() == 0 {
        assert(false);
    } else {
        let prefix = obj_versions.take(obj_versions.len() - 1);
        let last = obj_versions[obj_versions.len() - 1];
        if i < prefix.len() {
            assert(prefix[i] == obj_versions[i]);
            lemma_prior_slot_seq_contains_entry(prefix, i);
            let j = choose|j: int|
                0 <= j < prior_slot_seq(prefix).len() && prior_slot_seq(prefix)[j]
                    == obj_versions[i];
            if last.1.value > INITIAL_VERSION {
                assert(prior_slot_seq(obj_versions) == prior_slot_seq(prefix).push(last));
                assert(0 <= j < prior_slot_seq(obj_versions).len());
                assert(prior_slot_seq(obj_versions)[j] == prior_slot_seq(prefix)[j]);
            } else {
                assert(prior_slot_seq(obj_versions) == prior_slot_seq(prefix));
            }
        } else {
            assert(i == obj_versions.len() - 1);
            assert(last == obj_versions[i]);
            assert(last.1.value > INITIAL_VERSION);
            assert(prior_slot_seq(obj_versions) == prior_slot_seq(prefix).push(last));
            let j = prior_slot_seq(prefix).len() as int;
            assert(0 <= j < prior_slot_seq(obj_versions).len());
            assert(prior_slot_seq(obj_versions)[j] == last);
        }
    }
}

proof fn lemma_registered_values_above_initial(vdc: &TrustedVdc, registered: Map<ObjId, SeqNum>)
    requires
        vdc.well_formed(),
        vdc.registered_view() == registered,
    ensures
        forall|obj: ObjId|
            #![auto]
            registered.contains_key(obj) ==> registered[obj].value > INITIAL_VERSION,
{
    assert forall|obj: ObjId| #![auto] registered.contains_key(obj) implies registered[obj].value
        > INITIAL_VERSION by {
        assert(vdc.registered_view().contains_key(obj));
        assert(vdc.registered_view()[obj].value > INITIAL_VERSION);
    }
}

proof fn lemma_auth_ids_cover_task_slot_seqs(
    obj_versions: Seq<(ObjId, SeqNum)>,
    auth_ids: Map<ObjId, int>,
)
    requires
        forall|obj: ObjId|
            #![auto]
            obj_versions_write_set(obj_versions).contains(obj) ==> auth_ids.contains_key(obj),
    ensures
        forall|i: int|
            #![auto]
            0 <= i < prior_slot_seq(obj_versions).len() ==> auth_ids.contains_key(
                prior_slot_seq(obj_versions)[i].0,
            ),
        forall|i: int|
            #![auto]
            0 <= i < next_slot_seq(obj_versions).len() ==> auth_ids.contains_key(
                next_slot_seq(obj_versions)[i].0,
            ),
{
    assert forall|i: int|
        #![auto]
        0 <= i < prior_slot_seq(obj_versions).len() ==> auth_ids.contains_key(
            prior_slot_seq(obj_versions)[i].0,
        ) by {
        if 0 <= i < prior_slot_seq(obj_versions).len() {
            lemma_prior_slot_seq_entry_obj(obj_versions, i);
        }
    }
    lemma_next_slot_seq_len(obj_versions);
    assert forall|i: int|
        #![auto]
        0 <= i < next_slot_seq(obj_versions).len() ==> auth_ids.contains_key(
            next_slot_seq(obj_versions)[i].0,
        ) by {
        if 0 <= i < next_slot_seq(obj_versions).len() {
            lemma_next_slot_seq_entry(obj_versions, i);
            assert(obj_versions_write_set(obj_versions).contains(obj_versions[i].0)) by {
                assert(exists|j: int|
                    0 <= j < obj_versions.len() && #[trigger] obj_versions[j].0
                        == obj_versions[i].0);
            }
        }
    }
}

proof fn lemma_prior_slots_match_pending_take_caps(
    old_registered: Map<ObjId, SeqNum>,
    old_pending_take_caps: Map<(ObjId, SeqNum), TakeCap>,
    auth_ids: Map<ObjId, int>,
    obj_versions: Seq<(ObjId, SeqNum)>,
)
    requires
        pending_take_caps_match_registered(old_registered, old_pending_take_caps, auth_ids),
        task_spec_well_formed(obj_versions),
        obj_versions_match_registered_view(old_registered, obj_versions),
        forall|obj: ObjId|
            #![auto]
            old_registered.contains_key(obj) ==> old_registered[obj].value > INITIAL_VERSION,
    ensures
        forall|i: int|
            #![auto]
            0 <= i < prior_slot_seq(obj_versions).len() ==> old_pending_take_caps.contains_key(
                prior_slot_seq(obj_versions)[i],
            ),
        forall|i: int|
            #![auto]
            0 <= i < prior_slot_seq(obj_versions).len() ==> old_pending_take_caps[prior_slot_seq(
                obj_versions,
            )[i]] == take_cap_for_slot(prior_slot_seq(obj_versions)[i], auth_ids),
{
    assert forall|i: int|
        #![auto]
        0 <= i < prior_slot_seq(obj_versions).len() ==> old_pending_take_caps.contains_key(
            prior_slot_seq(obj_versions)[i],
        ) by {
        if 0 <= i < prior_slot_seq(obj_versions).len() {
            let slot = prior_slot_seq(obj_versions)[i];
            lemma_prior_slot_seq_entry(obj_versions, i);
            let j = choose|j: int|
                0 <= j < obj_versions.len() && #[trigger] obj_versions[j] == slot;
            lemma_registered_match_entry_at_or_after_initial(old_registered, obj_versions, j);
            assert(slot.1 == obj_versions[j].1);
            assert(slot.1.value > INITIAL_VERSION);
            if !old_registered.contains_key(slot.0) {
                assert(registered_version_from_view(old_registered, slot.0).value
                    == INITIAL_VERSION);
                assert(obj_versions[j].1 == registered_version_from_view(old_registered, slot.0));
                assert(false);
            }
            assert(old_registered[slot.0] == slot.1);
            lemma_pending_take_caps_match_registered_obj(
                old_registered,
                old_pending_take_caps,
                auth_ids,
                slot.0,
            );
            assert(old_pending_take_caps.contains_key(slot));
        }
    }
    assert forall|i: int|
        #![auto]
        0 <= i < prior_slot_seq(obj_versions).len() ==> old_pending_take_caps[prior_slot_seq(
            obj_versions,
        )[i]] == take_cap_for_slot(prior_slot_seq(obj_versions)[i], auth_ids) by {
        if 0 <= i < prior_slot_seq(obj_versions).len() {
            let slot = prior_slot_seq(obj_versions)[i];
            lemma_prior_slot_seq_entry(obj_versions, i);
            let j = choose|j: int|
                0 <= j < obj_versions.len() && #[trigger] obj_versions[j] == slot;
            lemma_registered_match_entry_at_or_after_initial(old_registered, obj_versions, j);
            assert(slot.1 == obj_versions[j].1);
            assert(slot.1.value > INITIAL_VERSION);
            if !old_registered.contains_key(slot.0) {
                assert(registered_version_from_view(old_registered, slot.0).value
                    == INITIAL_VERSION);
                assert(obj_versions[j].1 == registered_version_from_view(old_registered, slot.0));
                assert(false);
            }
            assert(old_registered[slot.0] == slot.1);
            lemma_pending_take_caps_match_registered_obj(
                old_registered,
                old_pending_take_caps,
                auth_ids,
                slot.0,
            );
            assert(old_pending_take_caps[slot].slot() == slot);
            assert(old_pending_take_caps[slot].auth_id() == auth_ids[slot.0]);
            lemma_take_cap_for_slot_fields(slot, auth_ids);
            assert(slot == (slot.0, old_registered[slot.0]));
            lemma_take_cap_extensionality(
                old_pending_take_caps[(slot.0, old_registered[slot.0])],
                take_cap_for_slot((slot.0, old_registered[slot.0]), auth_ids),
            );
        }
    }
}

proof fn lemma_generated_slot_sequences_are_unique(obj_versions: Seq<(ObjId, SeqNum)>)
    requires
        task_spec_well_formed(obj_versions),
    ensures
        forall|i: int, j: int|
            #![auto]
            0 <= i < j < prior_slot_seq(obj_versions).len() ==> prior_slot_seq(obj_versions)[i]
                != prior_slot_seq(obj_versions)[j],
        forall|i: int, j: int|
            #![auto]
            0 <= i < j < next_slot_seq(obj_versions).len() ==> next_slot_seq(obj_versions)[i]
                != next_slot_seq(obj_versions)[j],
{
    assert(unique_obj_ids(obj_versions));
    lemma_prior_slot_seq_unique(obj_versions);
    lemma_next_slot_seq_unique(obj_versions);
}

proof fn lemma_next_slots_are_fresh_after_take(
    old_registered: Map<ObjId, SeqNum>,
    old_pending_take_caps: Map<(ObjId, SeqNum), TakeCap>,
    auth_ids: Map<ObjId, int>,
    obj_versions: Seq<(ObjId, SeqNum)>,
    pending_after_take: Map<(ObjId, SeqNum), TakeCap>,
)
    requires
        pending_take_caps_match_registered(old_registered, old_pending_take_caps, auth_ids),
        task_spec_well_formed(obj_versions),
        obj_versions_match_registered_view(old_registered, obj_versions),
        forall|obj: ObjId|
            #![auto]
            old_registered.contains_key(obj) ==> old_registered[obj].value > INITIAL_VERSION,
        pending_after_take == old_pending_take_caps.remove_keys(
            slot_set(prior_slot_seq(obj_versions)),
        ),
    ensures
        forall|slot: (ObjId, SeqNum)|
            #![auto]
            slot_set(next_slot_seq(obj_versions)).contains(slot)
                ==> !pending_after_take.contains_key(slot),
{
    lemma_next_slot_seq_len(obj_versions);
    assert forall|slot: (ObjId, SeqNum)|
        #![auto]
        slot_set(next_slot_seq(obj_versions)).contains(
            slot,
        ) implies !pending_after_take.contains_key(slot) by {
        if pending_after_take.contains_key(slot) {
            assert(old_pending_take_caps.contains_key(slot));
            lemma_pending_take_caps_match_registered_slot(
                old_registered,
                old_pending_take_caps,
                auth_ids,
                slot,
            );
            let i = choose|i: int|
                0 <= i < next_slot_seq(obj_versions).len() && #[trigger] next_slot_seq(
                    obj_versions,
                )[i] == slot;
            lemma_next_slot_seq_entry(obj_versions, i);
            assert(0 <= i < obj_versions.len());
            lemma_registered_match_entry_at_or_after_initial(old_registered, obj_versions, i);
            assert(old_registered.contains_key(slot.0));
            assert(slot.1 == old_registered[slot.0]);
            assert(obj_versions[i].1 == old_registered[slot.0]);
            assert(slot.1 == obj_versions[i].1.next_spec());
            assert(obj_versions[i].1 == registered_version_from_view(old_registered, slot.0));
            assert(obj_versions[i].1.value < MAX_VERSION);
            assert(obj_versions[i].1.next_spec().value == obj_versions[i].1.value + 1);
            assert(obj_versions[i].1.next_spec().value != obj_versions[i].1.value);
            assert(false);
        }
    }
}

proof fn lemma_inserted_next_caps_match_auth_ids(
    obj_versions: Seq<(ObjId, SeqNum)>,
    auth_ids: Map<ObjId, int>,
    mid_pending_take_caps: Map<(ObjId, SeqNum), TakeCap>,
    new_pending_take_caps: Map<(ObjId, SeqNum), TakeCap>,
)
    requires
        forall|i: int|
            #![auto]
            0 <= i < next_slot_seq(obj_versions).len() ==> auth_ids.contains_key(
                next_slot_seq(obj_versions)[i].0,
            ),
        forall|slot: (ObjId, SeqNum)|
            #![auto]
            slot_set(next_slot_seq(obj_versions)).contains(slot)
                ==> new_pending_take_caps.contains_key(slot) && new_pending_take_caps[slot]
                == take_cap_for_slot(slot, auth_ids),
    ensures
        forall|slot: (ObjId, SeqNum)|
            #![auto]
            slot_set(next_slot_seq(obj_versions)).contains(slot) ==> auth_ids.contains_key(slot.0)
                && new_pending_take_caps.contains_key(slot) && new_pending_take_caps[slot].slot()
                == slot && new_pending_take_caps[slot].auth_id() == auth_ids[slot.0],
{
    assert forall|slot: (ObjId, SeqNum)|
        #![auto]
        slot_set(next_slot_seq(obj_versions)).contains(slot) implies auth_ids.contains_key(slot.0)
        && new_pending_take_caps.contains_key(slot) && new_pending_take_caps[slot].slot() == slot
        && new_pending_take_caps[slot].auth_id() == auth_ids[slot.0] by {
        lemma_take_cap_for_slot_fields(slot, auth_ids);
        assert(new_pending_take_caps[slot] == take_cap_for_slot(slot, auth_ids));
    }
}

proof fn lemma_old_registered_transition_facts(
    old_registered: Map<ObjId, SeqNum>,
    old_pending_take_caps: Map<(ObjId, SeqNum), TakeCap>,
    auth_ids: Map<ObjId, int>,
)
    requires
        pending_take_caps_match_registered(old_registered, old_pending_take_caps, auth_ids),
    ensures
        forall|obj: ObjId| #![auto] old_registered.contains_key(obj) ==> auth_ids.contains_key(obj),
        forall|obj: ObjId|
            #![auto]
            old_registered.contains_key(obj) ==> old_pending_take_caps.contains_key(
                (obj, old_registered[obj]),
            ) && old_pending_take_caps[(obj, old_registered[obj])].slot() == (
                obj,
                old_registered[obj],
            ) && old_pending_take_caps[(obj, old_registered[obj])].auth_id() == auth_ids[obj],
{
    assert forall|obj: ObjId|
        #![auto]
        old_registered.contains_key(obj) implies auth_ids.contains_key(obj) by {
        lemma_pending_take_caps_match_registered_obj(
            old_registered,
            old_pending_take_caps,
            auth_ids,
            obj,
        );
    }
    assert forall|obj: ObjId|
        #![auto]
        old_registered.contains_key(obj) implies old_pending_take_caps.contains_key(
        (obj, old_registered[obj]),
    ) && old_pending_take_caps[(obj, old_registered[obj])].slot() == (obj, old_registered[obj])
        && old_pending_take_caps[(obj, old_registered[obj])].auth_id() == auth_ids[obj] by {
        lemma_pending_take_caps_match_registered_obj(
            old_registered,
            old_pending_take_caps,
            auth_ids,
            obj,
        );
    }
}

proof fn lemma_registered_domain_after_verified_rt_registration(
    old_registered: Map<ObjId, SeqNum>,
    new_registered: Map<ObjId, SeqNum>,
    obj_versions: Seq<(ObjId, SeqNum)>,
)
    requires
        registered_view_after_verified_rt_registration(
            old_registered,
            new_registered,
            obj_versions,
        ),
    ensures
        new_registered.dom() == old_registered.dom().union(obj_versions_write_set(obj_versions)),
{
}

/// Preservation of an untouched object's take-cap in the forward direction.
///
/// When `obj` is in `new_registered` but was *not* in the task's write set, its
/// registered version is unchanged and its take-cap propagates from
/// `old_pending_take_caps` through `mid_pending_take_caps` to `new_pending_take_caps`.
/// This is plan cut-point (b): preservation of untouched registered slots.
proof fn lemma_untouched_obj_forward(
    old_registered: Map<ObjId, SeqNum>,
    new_registered: Map<ObjId, SeqNum>,
    old_pending_take_caps: Map<(ObjId, SeqNum), TakeCap>,
    mid_pending_take_caps: Map<(ObjId, SeqNum), TakeCap>,
    new_pending_take_caps: Map<(ObjId, SeqNum), TakeCap>,
    auth_ids: Map<ObjId, int>,
    obj_versions: Seq<(ObjId, SeqNum)>,
    obj: ObjId,
)
    requires
        pending_take_caps_match_registered(old_registered, old_pending_take_caps, auth_ids),
        registered_view_after_verified_rt_registration(
            old_registered,
            new_registered,
            obj_versions,
        ),
        mid_pending_take_caps == old_pending_take_caps.remove_keys(
            slot_set(prior_slot_seq(obj_versions)),
        ),
        forall|slot: (ObjId, SeqNum)|
            #![auto]
            mid_pending_take_caps.contains_key(slot) ==> new_pending_take_caps.contains_key(slot)
                && new_pending_take_caps[slot] == mid_pending_take_caps[slot],
        new_registered.contains_key(obj),
        !obj_versions_write_set(obj_versions).contains(obj),
    ensures
        auth_ids.contains_key(obj),
        new_pending_take_caps.contains_key((obj, new_registered[obj])),
        new_pending_take_caps[(obj, new_registered[obj])].slot() == (obj, new_registered[obj]),
        new_pending_take_caps[(obj, new_registered[obj])].auth_id() == auth_ids[obj],
{
    assert(old_registered.dom().contains(obj));
    assert(old_registered.contains_key(obj));
    lemma_pending_take_caps_match_registered_obj(
        old_registered,
        old_pending_take_caps,
        auth_ids,
        obj,
    );
    assert(new_registered[obj] == old_registered[obj]);
    let slot = (obj, old_registered[obj]);
    assert(!slot_set(prior_slot_seq(obj_versions)).contains((obj, old_registered[obj]))) by {
        if slot_set(prior_slot_seq(obj_versions)).contains((obj, old_registered[obj])) {
            let i = choose|i: int|
                0 <= i < prior_slot_seq(obj_versions).len() && prior_slot_seq(obj_versions)[i] == (
                    obj,
                    old_registered[obj],
                );
            lemma_prior_slot_seq_entry(obj_versions, i);
            let j = choose|j: int|
                0 <= j < obj_versions.len() && #[trigger] obj_versions[j] == prior_slot_seq(
                    obj_versions,
                )[i];
            assert(obj_versions[j].0 == obj);
            assert(obj_versions[j].1 == old_registered[obj]);
            assert(obj_versions_write_set(obj_versions).contains(obj));
        }
    }
    assert(mid_pending_take_caps.contains_key(slot));
    assert(mid_pending_take_caps[slot] == old_pending_take_caps[slot]);
    assert(new_pending_take_caps.contains_key(slot));
    assert(new_pending_take_caps[slot] == mid_pending_take_caps[slot]);
}

/// Preservation of a slot's registration in the backward direction.
///
/// When `slot` is in `new_pending_take_caps` but was *not* among the freshly
/// inserted `next_slot_seq` slots, it must have survived through `mid` from the
/// old map; therefore its object was not written by this task and the registration
/// invariant is inherited from the old state.
/// This is plan cut-point (b): preservation of untouched registered slots.
proof fn lemma_preserved_slot_backward(
    old_registered: Map<ObjId, SeqNum>,
    new_registered: Map<ObjId, SeqNum>,
    old_pending_take_caps: Map<(ObjId, SeqNum), TakeCap>,
    mid_pending_take_caps: Map<(ObjId, SeqNum), TakeCap>,
    new_pending_take_caps: Map<(ObjId, SeqNum), TakeCap>,
    auth_ids: Map<ObjId, int>,
    obj_versions: Seq<(ObjId, SeqNum)>,
    slot: (ObjId, SeqNum),
)
    requires
        pending_take_caps_match_registered(old_registered, old_pending_take_caps, auth_ids),
        task_spec_well_formed(obj_versions),
        obj_versions_match_registered_view(old_registered, obj_versions),
        forall|obj: ObjId|
            #![auto]
            old_registered.contains_key(obj) ==> old_registered[obj].value > INITIAL_VERSION,
        registered_view_after_verified_rt_registration(
            old_registered,
            new_registered,
            obj_versions,
        ),
        mid_pending_take_caps == old_pending_take_caps.remove_keys(
            slot_set(prior_slot_seq(obj_versions)),
        ),
        new_pending_take_caps.dom() == mid_pending_take_caps.dom().union(
            slot_set(next_slot_seq(obj_versions)),
        ),
        forall|s: (ObjId, SeqNum)|
            #![auto]
            mid_pending_take_caps.contains_key(s) ==> new_pending_take_caps.contains_key(s)
                && new_pending_take_caps[s] == mid_pending_take_caps[s],
        new_pending_take_caps.contains_key(slot),
        !slot_set(next_slot_seq(obj_versions)).contains(slot),
    ensures
        new_registered.contains_key(slot.0),
        new_registered[slot.0] == slot.1,
        auth_ids.contains_key(slot.0),
        new_pending_take_caps[slot].slot() == slot,
        new_pending_take_caps[slot].auth_id() == auth_ids[slot.0],
{
    assert(mid_pending_take_caps.contains_key(slot)) by {
        assert(new_pending_take_caps.dom().contains(slot));
        if !mid_pending_take_caps.contains_key(slot) {
            assert(!mid_pending_take_caps.dom().contains(slot));
            assert(slot_set(next_slot_seq(obj_versions)).contains(slot));
        }
    }
    assert(new_pending_take_caps[slot] == mid_pending_take_caps[slot]);
    assert(old_pending_take_caps.remove_keys(slot_set(prior_slot_seq(obj_versions))).contains_key(
        slot,
    ));
    assert(old_pending_take_caps.contains_key(slot));
    lemma_pending_take_caps_match_registered_slot(
        old_registered,
        old_pending_take_caps,
        auth_ids,
        slot,
    );
    assert(!obj_versions_write_set(obj_versions).contains(slot.0)) by {
        if obj_versions_write_set(obj_versions).contains(slot.0) {
            let i = choose|i: int|
                0 <= i < obj_versions.len() && #[trigger] obj_versions[i].0 == slot.0;
            lemma_registered_match_entry_at_or_after_initial(old_registered, obj_versions, i);
            assert(obj_versions[i].1 == old_registered[slot.0]);
            assert(obj_versions[i].1.value > INITIAL_VERSION);
            assert(obj_versions[i] == slot);
            lemma_prior_slot_seq_contains_entry(obj_versions, i);
            assert(slot_set(prior_slot_seq(obj_versions)).contains(slot));
            assert(!old_pending_take_caps.remove_keys(
                slot_set(prior_slot_seq(obj_versions)),
            ).contains_key(slot));
            assert(false);
        }
    }
    assert(new_registered[slot.0] == old_registered[slot.0]);
}

proof fn lemma_pending_take_caps_after_verified_rt_registration(
    old_registered: Map<ObjId, SeqNum>,
    new_registered: Map<ObjId, SeqNum>,
    auth_ids: Map<ObjId, int>,
    obj_versions: Seq<(ObjId, SeqNum)>,
    old_pending_take_caps: Map<(ObjId, SeqNum), TakeCap>,
    mid_pending_take_caps: Map<(ObjId, SeqNum), TakeCap>,
    new_pending_take_caps: Map<(ObjId, SeqNum), TakeCap>,
)
    requires
        pending_take_caps_match_registered(old_registered, old_pending_take_caps, auth_ids),
        task_spec_well_formed(obj_versions),
        obj_versions_match_registered_view(old_registered, obj_versions),
        forall|obj: ObjId|
            #![auto]
            obj_versions_write_set(obj_versions).contains(obj) ==> auth_ids.contains_key(obj),
        forall|obj: ObjId| #![auto] old_registered.contains_key(obj) ==> auth_ids.contains_key(obj),
        forall|obj: ObjId|
            #![auto]
            old_registered.contains_key(obj) ==> old_pending_take_caps.contains_key(
                (obj, old_registered[obj]),
            ) && old_pending_take_caps[(obj, old_registered[obj])].slot() == (
                obj,
                old_registered[obj],
            ) && old_pending_take_caps[(obj, old_registered[obj])].auth_id() == auth_ids[obj],
        forall|obj: ObjId|
            #![auto]
            old_registered.contains_key(obj) ==> old_registered[obj].value > INITIAL_VERSION,
        registered_view_after_verified_rt_registration(
            old_registered,
            new_registered,
            obj_versions,
        ),
        mid_pending_take_caps == old_pending_take_caps.remove_keys(
            slot_set(prior_slot_seq(obj_versions)),
        ),
        new_pending_take_caps.dom() == mid_pending_take_caps.dom().union(
            slot_set(next_slot_seq(obj_versions)),
        ),
        forall|slot: (ObjId, SeqNum)|
            #![auto]
            slot_set(next_slot_seq(obj_versions)).contains(slot) ==> auth_ids.contains_key(slot.0)
                && new_pending_take_caps.contains_key(slot) && new_pending_take_caps[slot].slot()
                == slot && new_pending_take_caps[slot].auth_id() == auth_ids[slot.0],
        forall|slot: (ObjId, SeqNum)|
            #![auto]
            mid_pending_take_caps.contains_key(slot) ==> new_pending_take_caps.contains_key(slot)
                && new_pending_take_caps[slot] == mid_pending_take_caps[slot],
    ensures
        pending_take_caps_match_registered(new_registered, new_pending_take_caps, auth_ids),
{
    lemma_next_slot_seq_len(obj_versions);
    lemma_registered_domain_after_verified_rt_registration(
        old_registered,
        new_registered,
        obj_versions,
    );
    assert forall|obj: ObjId| #[trigger]
        new_registered.contains_key(obj) implies auth_ids.contains_key(obj)
        && new_pending_take_caps.contains_key((obj, new_registered[obj])) && new_pending_take_caps[(
        obj,
        new_registered[obj],
    )].slot() == (obj, new_registered[obj]) && new_pending_take_caps[(
        obj,
        new_registered[obj],
    )].auth_id() == auth_ids[obj] by {
        if obj_versions_write_set(obj_versions).contains(obj) {
            assert(auth_ids.contains_key(obj));
            let i = choose|i: int|
                0 <= i < obj_versions.len() && #[trigger] obj_versions[i].0 == obj;
            assert(0 <= i < next_slot_seq(obj_versions).len());
            lemma_next_slot_seq_entry(obj_versions, i);
            lemma_registered_match_entry_at_or_after_initial(old_registered, obj_versions, i);
            assert(new_registered[obj] == registered_version_from_view(
                old_registered,
                obj,
            ).next_spec());
            assert(obj_versions[i].1 == registered_version_from_view(old_registered, obj));
            assert(next_slot_seq(obj_versions)[i] == (obj, new_registered[obj]));
            assert(slot_set(next_slot_seq(obj_versions)).contains((obj, new_registered[obj])));
            assert(new_pending_take_caps.contains_key((obj, new_registered[obj])));
            assert(new_pending_take_caps[(obj, new_registered[obj])].slot() == (
                obj,
                new_registered[obj],
            ));
            assert(new_pending_take_caps[(obj, new_registered[obj])].auth_id() == auth_ids[obj]);
        } else {
            lemma_untouched_obj_forward(
                old_registered,
                new_registered,
                old_pending_take_caps,
                mid_pending_take_caps,
                new_pending_take_caps,
                auth_ids,
                obj_versions,
                obj,
            );
        }
    }
    assert forall|slot: (ObjId, SeqNum)| #[trigger]
        new_pending_take_caps.contains_key(slot) implies new_registered.contains_key(slot.0)
        && new_registered[slot.0] == slot.1 && auth_ids.contains_key(slot.0)
        && new_pending_take_caps[slot].slot() == slot && new_pending_take_caps[slot].auth_id()
        == auth_ids[slot.0] by {
        if slot_set(next_slot_seq(obj_versions)).contains(slot) {
            assert(auth_ids.contains_key(slot.0));
            assert(obj_versions_write_set(obj_versions).contains(slot.0)) by {
                let i = choose|i: int|
                    0 <= i < next_slot_seq(obj_versions).len() && #[trigger] next_slot_seq(
                        obj_versions,
                    )[i] == slot;
                lemma_next_slot_seq_entry(obj_versions, i);
                assert(obj_versions[i].0 == slot.0);
            }
            assert(new_registered.contains_key(slot.0));
            assert(new_registered[slot.0] == registered_version_from_view(
                old_registered,
                slot.0,
            ).next_spec());
            let i = choose|i: int|
                0 <= i < next_slot_seq(obj_versions).len() && #[trigger] next_slot_seq(
                    obj_versions,
                )[i] == slot;
            lemma_next_slot_seq_entry(obj_versions, i);
            lemma_registered_match_entry_at_or_after_initial(old_registered, obj_versions, i);
            assert(obj_versions[i].1 == registered_version_from_view(old_registered, slot.0));
            assert(slot == (slot.0, new_registered[slot.0]));
        } else {
            lemma_preserved_slot_backward(
                old_registered,
                new_registered,
                old_pending_take_caps,
                mid_pending_take_caps,
                new_pending_take_caps,
                auth_ids,
                obj_versions,
                slot,
            );
        }
    }
    assert(pending_take_caps_match_registered(new_registered, new_pending_take_caps, auth_ids));
}

proof fn take_take_caps_for_slots(
    slots: Seq<(ObjId, SeqNum)>,
    auth_ids: Map<ObjId, int>,
    tracked pending_take_caps: &mut Map<(ObjId, SeqNum), TakeCap>,
) -> (tracked result: Seq<TakeCap>)
    requires
        forall|i: int| #![auto] 0 <= i < slots.len() ==> auth_ids.contains_key(slots[i].0),
        forall|i: int|
            #![auto]
            0 <= i < slots.len() ==> old(pending_take_caps).contains_key(slots[i]),
        forall|i: int|
            #![auto]
            0 <= i < slots.len() ==> old(pending_take_caps)[slots[i]] == take_cap_for_slot(
                slots[i],
                auth_ids,
            ),
        forall|i: int, j: int| #![auto] 0 <= i < j < slots.len() ==> slots[i] != slots[j],
    ensures
        result == take_cap_seq_for_slots(slots, auth_ids),
        *pending_take_caps == old(pending_take_caps).remove_keys(slot_set(slots)),
    decreases slots.len(),
{
    if slots.len() == 0 {
        assert(take_cap_seq_for_slots(slots, auth_ids) == Seq::<TakeCap>::empty());
        assert(*pending_take_caps =~= old(pending_take_caps).remove_keys(slot_set(slots))) by {
            assert(slot_set(slots) =~= Set::<(ObjId, SeqNum)>::empty()) by {
                assert forall|k: (ObjId, SeqNum)| #![auto] !slot_set(slots).contains(k) by {
                    if slot_set(slots).contains(k) {
                        let idx = choose|idx: int|
                            0 <= idx < slots.len() && #[trigger] slots[idx] == k;
                        assert(false);
                    }
                }
            }
        }
        Seq::<TakeCap>::tracked_empty()
    } else {
        let prefix = slots.take(slots.len() - 1);
        let last_slot = slots[slots.len() - 1];
        let tracked prefix_result = take_take_caps_for_slots(prefix, auth_ids, pending_take_caps);
        // After recursive call: *pending_take_caps == old(*pending_take_caps).remove_keys(slot_set(prefix))
        assert((*pending_take_caps).contains_key(last_slot)) by {
            assert(old(pending_take_caps).contains_key(last_slot));
            assert(!slot_set(prefix).contains(last_slot)) by {
                if slot_set(prefix).contains(last_slot) {
                    let k = choose|k: int|
                        0 <= k < prefix.len() && #[trigger] prefix[k] == last_slot;
                    assert(slots[k] == last_slot);
                    assert(k < slots.len() - 1);
                    assert(slots[k] != slots[slots.len() - 1]);
                    assert(false);
                }
            }
        }
        let tracked last_cap = pending_take_caps.tracked_remove(last_slot);
        assert(last_cap == take_cap_for_slot(last_slot, auth_ids)) by {
            assert(old(pending_take_caps)[last_slot] == take_cap_for_slot(last_slot, auth_ids));
        }
        let tracked mut result = prefix_result;
        result.tracked_push(last_cap);
        assert(result == take_cap_seq_for_slots(slots, auth_ids)) by {
            assert(take_cap_seq_for_slots(slots, auth_ids) == take_cap_seq_for_slots(
                prefix,
                auth_ids,
            ).push(take_cap_for_slot(last_slot, auth_ids)));
        }
        assert(*pending_take_caps =~= old(pending_take_caps).remove_keys(slot_set(slots))) by {
            assert(slot_set(slots) =~= slot_set(prefix).insert(last_slot)) by {
                assert forall|k: (ObjId, SeqNum)|
                    #![auto]
                    slot_set(slots).contains(k) <==> slot_set(prefix).insert(last_slot).contains(
                        k,
                    ) by {
                    if slot_set(slots).contains(k) {
                        let idx = choose|idx: int|
                            0 <= idx < slots.len() && #[trigger] slots[idx] == k;
                        if idx < prefix.len() {
                            assert(prefix[idx] == k);
                        } else {
                            assert(idx == slots.len() - 1);
                        }
                    }
                    if slot_set(prefix).contains(k) {
                        let idx = choose|idx: int|
                            0 <= idx < prefix.len() && #[trigger] prefix[idx] == k;
                        assert(slots[idx] == k);
                    }
                }
            }
        }
        result
    }
}

proof fn insert_take_caps_for_slots(
    slots: Seq<(ObjId, SeqNum)>,
    auth_ids: Map<ObjId, int>,
    tracked pending_take_caps: &mut Map<(ObjId, SeqNum), TakeCap>,
) -> (tracked result: Seq<PublishCap>)
    requires
        forall|i: int| #![auto] 0 <= i < slots.len() ==> auth_ids.contains_key(slots[i].0),
        forall|i: int, j: int| #![auto] 0 <= i < j < slots.len() ==> slots[i] != slots[j],
        forall|slot: (ObjId, SeqNum)|
            #![auto]
            slot_set(slots).contains(slot) ==> !old(pending_take_caps).contains_key(slot),
    ensures
        result == publish_cap_seq_for_slots(slots, auth_ids),
        pending_take_caps.dom() == old(pending_take_caps).dom().union(slot_set(slots)),
        forall|slot: (ObjId, SeqNum)|
            #![auto]
            slot_set(slots).contains(slot) ==> pending_take_caps.contains_key(slot)
                && pending_take_caps[slot] == take_cap_for_slot(slot, auth_ids),
        forall|slot: (ObjId, SeqNum)|
            #![auto]
            old(pending_take_caps).contains_key(slot) ==> pending_take_caps.contains_key(slot)
                && pending_take_caps[slot] == old(pending_take_caps)[slot],
    decreases slots.len(),
{
    if slots.len() == 0 {
        assert(publish_cap_seq_for_slots(slots, auth_ids) == Seq::<PublishCap>::empty());
        assert(pending_take_caps.dom() == old(pending_take_caps).dom().union(slot_set(slots))) by {
            assert(slot_set(slots) =~= Set::<(ObjId, SeqNum)>::empty()) by {
                assert forall|k: (ObjId, SeqNum)| #![auto] !slot_set(slots).contains(k) by {
                    if slot_set(slots).contains(k) {
                        let idx = choose|idx: int|
                            0 <= idx < slots.len() && #[trigger] slots[idx] == k;
                        assert(false);
                    }
                }
            }
        }
        assert forall|slot: (ObjId, SeqNum)|
            #![auto]
            slot_set(slots).contains(slot) implies pending_take_caps.contains_key(slot)
            && pending_take_caps[slot] == take_cap_for_slot(slot, auth_ids) by {
            assert(false);
        }
        assert forall|slot: (ObjId, SeqNum)|
            #![auto]
            old(pending_take_caps).contains_key(slot) implies pending_take_caps.contains_key(slot)
            && pending_take_caps[slot] == old(pending_take_caps)[slot] by {}
        Seq::<PublishCap>::tracked_empty()
    } else {
        let prefix = slots.take(slots.len() - 1);
        let last_slot = slots[slots.len() - 1];
        let tracked mut prefix_result = insert_take_caps_for_slots(
            prefix,
            auth_ids,
            pending_take_caps,
        );
        assert(!pending_take_caps.contains_key(last_slot)) by {
            assert(!old(pending_take_caps).contains_key(last_slot));
            assert(!slot_set(prefix).contains(last_slot)) by {
                if slot_set(prefix).contains(last_slot) {
                    let k = choose|k: int|
                        0 <= k < prefix.len() && #[trigger] prefix[k] == last_slot;
                    assert(slots[k] == last_slot);
                    assert(k < slots.len() - 1);
                    assert(slots[k] != slots[slots.len() - 1]);
                    assert(false);
                }
            }
        }
        let tracked last_take_cap = materialize_issued_take_cap(last_slot, auth_ids[last_slot.0]);
        pending_take_caps.tracked_insert(last_slot, last_take_cap);
        let tracked last_publish_cap = materialize_issued_publish_cap(
            last_slot,
            auth_ids[last_slot.0],
        );
        prefix_result.tracked_push(last_publish_cap);
        assert(prefix_result == publish_cap_seq_for_slots(slots, auth_ids)) by {
            assert(publish_cap_seq_for_slots(slots, auth_ids) == publish_cap_seq_for_slots(
                prefix,
                auth_ids,
            ).push(publish_cap_for_slot(last_slot, auth_ids)));
        }
        assert(pending_take_caps.dom() == old(pending_take_caps).dom().union(slot_set(slots))) by {
            assert(slot_set(slots) =~= slot_set(prefix).insert(last_slot)) by {
                assert forall|k: (ObjId, SeqNum)|
                    #![auto]
                    slot_set(slots).contains(k) <==> slot_set(prefix).insert(last_slot).contains(
                        k,
                    ) by {
                    if slot_set(slots).contains(k) {
                        let idx = choose|idx: int|
                            0 <= idx < slots.len() && #[trigger] slots[idx] == k;
                        if idx < prefix.len() {
                            assert(prefix[idx] == k);
                        } else {
                            assert(idx == slots.len() - 1);
                        }
                    }
                    if slot_set(prefix).contains(k) {
                        let idx = choose|idx: int|
                            0 <= idx < prefix.len() && #[trigger] prefix[idx] == k;
                        assert(slots[idx] == k);
                    }
                }
            }
        }
        assert forall|slot: (ObjId, SeqNum)|
            #![auto]
            slot_set(slots).contains(slot) implies pending_take_caps.contains_key(slot)
            && pending_take_caps[slot] == take_cap_for_slot(slot, auth_ids) by {
            if slot == last_slot {
                assert(pending_take_caps[last_slot] == issued_take_cap(
                    last_slot,
                    auth_ids[last_slot.0],
                ));
            } else {
                assert(slot_set(prefix).contains(slot)) by {
                    let i = choose|i: int| 0 <= i < slots.len() && #[trigger] slots[i] == slot;
                    assert(i < slots.len() - 1);
                    assert(prefix[i] == slot);
                }
            }
        }
        assert forall|slot: (ObjId, SeqNum)|
            #![auto]
            old(pending_take_caps).contains_key(slot) implies pending_take_caps.contains_key(slot)
            && pending_take_caps[slot] == old(pending_take_caps)[slot] by {
            assert(slot != last_slot);
        }
        prefix_result
    }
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

    /// Controller well-formedness.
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
        let tracked pending_take_caps = Map::<(ObjId, SeqNum), TakeCap>::tracked_empty();
        TrustedVdcState {
            registered: Map::empty(),
            allocated_task_ids: Set::empty(),
            pending_take_caps,
        }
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

    /// Get-or-create an `AuthorityCell` for the given `(obj, seq)` slot.
    ///
    /// If the slot already has a cell (created by a predecessor), returns it.
    /// Otherwise, creates a fresh cell and inserts it.
    #[verifier::external_body]
    fn get_or_create(&self, obj_id: ObjId, seq_num: SeqNum, Ghost(auth_id): Ghost<int>) -> (result:
        Arc<AuthorityCell>)
        ensures
            result.slot() == (obj_id, seq_num),
            result.auth_id() == auth_id,
    {
        // `auth_id` is a spec-only parameter at this boundary. The exec body
        // does not inspect ghost state from the `DashMap`; the postcondition is
        // part of the trusted `external_body` contract for this lookup step.
        self.map.entry((obj_id.id, seq_num.value)).or_insert_with(
            || Arc::new(AuthorityCell::new(obj_id, seq_num, Ghost::assume_new())),
        ).clone()
    }

    #[cfg(debug_assertions)]
    #[verifier::external_body]
    fn debug_assert_fresh_task_id(&self, task_id: u64) {
        self.debug_task_ids.assert_fresh(task_id);
    }

    /// Fused slot computation + cell lookup.
    ///
    /// Iterates `obj_versions` once, computing prior/next slots inline and
    /// looking up or creating the corresponding `AuthorityCell`s.
    /// No intermediate slot vectors are allocated. Each entry access goes
    /// through `dashmap::DashMap`'s per-shard locking.
    /// Trusted registration bridge from concrete `DashMap` slots to the
    /// logical `registered_view()` model.
    ///
    /// `get_or_create` already narrows the raw `DashMap::entry` interaction to
    /// a per-slot shell. The `auth_ids` argument is threaded through the
    /// trusted postconditions only; the exec body still performs opaque
    /// `DashMap` lookups and uses `Ghost::assume_new()` at the constructor site.
    /// This method remains `external_body` because the post-state relation on
    /// `registered_view()` / `allocated_task_ids()` is carried by
    /// uninterpreted specs rather than a verified concrete representation.
    #[verifier::external_body]
    pub(crate) fn register_handles_primitive(
        &self,
        task_id: u64,
        obj_versions: &Vec<(ObjId, SeqNum)>,
        Ghost(auth_ids): Ghost<Map<ObjId, int>>,
        Ghost(registered_before): Ghost<Map<ObjId, SeqNum>>,
        Ghost(allocated_before): Ghost<Set<TaskId>>,
    ) -> (result: (Vec<Arc<AuthorityCell>>, Vec<Arc<AuthorityCell>>))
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
            result.0.len() == prior_slot_seq(obj_versions@).len(),
            result.1.len() == next_slot_seq(obj_versions@).len(),
            forall|i: int|
                #![auto]
                0 <= i < result.0.len() ==> result.0[i].slot() == prior_slot_seq(obj_versions@)[i],
            forall|i: int|
                #![auto]
                0 <= i < result.0.len() ==> result.0[i].auth_id() == auth_ids[prior_slot_seq(
                    obj_versions@,
                )[i].0],
            forall|i: int|
                #![auto]
                0 <= i < result.1.len() ==> result.1[i].slot() == next_slot_seq(obj_versions@)[i],
            forall|i: int|
                #![auto]
                0 <= i < result.1.len() ==> result.1[i].auth_id() == auth_ids[next_slot_seq(
                    obj_versions@,
                )[i].0],
    {
        #[cfg(debug_assertions)]
        self.debug_assert_fresh_task_id(task_id);

        let mut prior_cells = Vec::new();
        let mut next_cells = Vec::with_capacity(obj_versions.len());

        for (obj_id, seq_num) in obj_versions {
            // Prior slot: only for non-initial versions.
            if seq_num.value > INITIAL_VERSION {
                prior_cells.push(self.get_or_create(*obj_id, *seq_num, Ghost::assume_new()));
            }
            // Next slot: always (successor version).

            let next_seq = SeqNum { value: seq_num.value + 1 };
            next_cells.push(self.get_or_create(*obj_id, next_seq, Ghost::assume_new()));
        }

        (prior_cells, next_cells)
    }

    /// Register a normal verified-runtime task and return the concrete slot/handle
    /// bundle used by the worker path.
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
            pending_take_caps_match_registered(
                old(state).registered,
                old(state).pending_take_caps,
                auth_ids,
            ),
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
            pending_take_caps_match_registered(state.registered, state.pending_take_caps, auth_ids),
            result.prior_cells.len() == prior_slot_seq(task_spec.view()).len(),
            result.next_cells.len() == next_slot_seq(task_spec.view()).len(),
            result.prior_take_caps@ == take_cap_seq_for_slots(
                prior_slot_seq(task_spec.view()),
                auth_ids,
            ),
            result.next_publish_caps@ == publish_cap_seq_for_slots(
                next_slot_seq(task_spec.view()),
                auth_ids,
            ),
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
    {
        let ghost old_registered = old(state).registered;
        let ghost old_pending_take_caps = old(state).pending_take_caps;
        proof {
            lemma_registered_values_above_initial(self, old_registered);
        }
        let obj_versions = task_spec.as_vec();
        let (prior_cells, next_cells) = self.register_handles_primitive(
            task_id,
            obj_versions,
            Ghost(auth_ids),
            Ghost(old(state).registered),
            Ghost(old(state).allocated_task_ids),
        );
        let tracked prior_take_caps;
        let tracked next_publish_caps;
        proof {
            let ghost task_view = task_spec.view();
            let ghost prior_slots = prior_slot_seq(task_view);
            let ghost next_slots = next_slot_seq(task_view);
            lemma_auth_ids_cover_task_slot_seqs(task_view, auth_ids);
            lemma_generated_slot_sequences_are_unique(task_view);
            lemma_prior_slots_match_pending_take_caps(
                old_registered,
                old_pending_take_caps,
                auth_ids,
                task_view,
            );
            prior_take_caps =
            take_take_caps_for_slots(prior_slots, auth_ids, &mut state.pending_take_caps);
            let ghost pending_after_take = state.pending_take_caps;
            assert(pending_after_take == old_pending_take_caps.remove_keys(slot_set(prior_slots)));
            lemma_next_slots_are_fresh_after_take(
                old_registered,
                old_pending_take_caps,
                auth_ids,
                task_view,
                pending_after_take,
            );
            next_publish_caps =
            insert_take_caps_for_slots(next_slots, auth_ids, &mut state.pending_take_caps);
            state.registered = self.registered_view();
            state.allocated_task_ids = self.allocated_task_ids();
            lemma_registered_view_after_verified_rt_registration_fn(
                old_registered,
                state.registered,
                task_view,
            );
            lemma_old_registered_transition_facts(old_registered, old_pending_take_caps, auth_ids);
            lemma_inserted_next_caps_match_auth_ids(
                task_view,
                auth_ids,
                pending_after_take,
                state.pending_take_caps,
            );
            lemma_pending_take_caps_after_verified_rt_registration(
                old_registered,
                state.registered,
                auth_ids,
                task_view,
                old(state).pending_take_caps,
                pending_after_take,
                state.pending_take_caps,
            );
        }
        proof {
            assert(state.registered == registered_view_after_verified_rt_registration_fn(
                old_registered,
                task_spec.view(),
            ));
            assert(pending_take_caps_match_registered(
                state.registered,
                state.pending_take_caps,
                auth_ids,
            ));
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
