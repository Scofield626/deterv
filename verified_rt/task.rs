// Copyright (c) Mysten Labs, Inc.
// SPDX-License-Identifier: Apache-2.0
#![warn(unsafe_code)]
//! Task lifecycle using a thread pool with synchronous primitives.
//!
//! `spawn_task_verified_concurrent` replaces `unverified_rt::spawn_task`
//! with a pool-based implementation using synchronous primitives that
//! live entirely in the Verus world.  The worker performs per-object
//! write permit commits via `commit_effects_concurrent`.
use std::sync::Arc;
use std::vec::Vec;

use super::authority_cell::{
    wait_on_prior_cells_untyped, AuthorityCell, CellInvariant, PublishCap, TakeCap,
};
use super::pool::{PoolHandle, TrustedPool};
use super::state::ConcurrentRtState;
use super::vdc::{
    lemma_next_slot_seq_entry, lemma_next_slot_seq_len, lemma_prior_slot_seq_entry_obj,
    lemma_publish_cap_for_slot_fields, lemma_publish_cap_seq_for_slots_entry,
    lemma_publish_cap_seq_for_slots_len, lemma_registered_match_entry_at_or_after_initial,
    lemma_take_cap_for_slot_fields, lemma_take_cap_seq_for_slots_entry,
    lemma_take_cap_seq_for_slots_len, next_slot_seq, obj_versions_match_registered_view,
    obj_versions_write_set, pending_take_caps_match_registered, prior_slot_seq,
    publish_cap_seq_for_slots, registered_version_from_view,
    registered_view_after_verified_rt_registration, take_cap_seq_for_slots, task_spec_well_formed,
    TaskSpec, TrustedVdc, TrustedVdcState, VerifiedRtExecHandleBundle,
};
use crate::framework::concurrent_boundary::{
    commit_effects_concurrent, write_permit_seq_matches_invariants, write_permits_match_invariants,
};
use crate::framework::concurrent_ghost::{ObjInvariant, WritePermit, WritePermitList};
use crate::framework::store::{CommitStore, ReadOnly, ReadWrite, StoreHandle};
use crate::framework::types::*;
use vstd::invariant::{create_open_invariant_credit, OpenInvariantCredit};
use vstd::map::{group_map_axioms, Map};
use vstd::prelude::*;
use vstd::seq::{group_seq_axioms, Seq};
use vstd::set::Set;

verus! {

/// Trusted user-closure invocation over a read-only store view.
///
/// The closure body itself is opaque to Verus. The typestate-only store cast is
/// narrowed to `StoreHandle::as_read_only`, so this boundary is only
/// responsible for invoking the user-supplied exec closure once with that
/// borrowed read-only handle.
#[verifier::external_body]
fn invoke_task_body_with_store<
    S: CommitStore + 'static,
    F: FnOnce(&StoreHandle<S, ReadOnly>) -> (T, Vec<(ObjId, S::Value)>) + Send + 'static,
    T: Send + 'static,
>(store: &StoreHandle<S, ReadWrite>, body: F) -> (result: (T, Vec<(ObjId, S::Value)>)) {
    body(store.as_read_only())
}

pub(crate) struct ConcurrentTaskRegistration {
    exec_bundle: VerifiedRtExecHandleBundle,
    task_invariants: Ghost<Map<ObjId, ObjInvariant>>,
    initial_permits: Tracked<Map<ObjId, WritePermit>>,
}

pub open spec fn initial_task_objs(obj_versions: Seq<(ObjId, SeqNum)>) -> Set<ObjId> {
    // Only first writers consume the coordinator's initial write permit pool. Later
    // versions of the same object are materialized from waited predecessor
    // authority cells by `materialize_task_write_permits_rec`.
    Set::new(
        |obj: ObjId|
            exists|i: int|
                0 <= i < obj_versions.len() && #[trigger] obj_versions[i].0 == obj
                    && obj_versions[i].1.value == INITIAL_VERSION,
    )
}

pub open spec fn invariant_auth_ids(invariants: Map<ObjId, ObjInvariant>) -> Map<ObjId, int> {
    Map::new(|obj: ObjId| invariants.contains_key(obj), |obj: ObjId| invariants[obj].constant().1)
}

pub open spec fn task_invariant_seq(
    invariants: Map<ObjId, ObjInvariant>,
    obj_versions: Seq<(ObjId, SeqNum)>,
) -> Seq<ObjInvariant>
    recommends
        forall|obj: ObjId|
            obj_versions_write_set(obj_versions).contains(obj) ==> invariants.contains_key(obj),
{
    Seq::new(obj_versions.len(), |i: int| invariants[obj_versions[i].0])
}

pub open spec fn initial_permit_map_matches_task(
    initial_permits: Map<ObjId, WritePermit>,
    invariants: Map<ObjId, ObjInvariant>,
    obj_versions: Seq<(ObjId, SeqNum)>,
) -> bool {
    &&& initial_permits.dom() == initial_task_objs(obj_versions)
    &&& forall|obj: ObjId|
        #![auto]
        initial_permits.contains_key(obj) ==> invariants.contains_key(obj)
            && invariants[obj].constant().0 == obj && invariants[obj].constant().1
            == initial_permits[obj].auth_id && initial_permits[obj].obj == obj
            && initial_permits[obj].version().value == INITIAL_VERSION && initial_permits[obj].wf()
}

pub(crate) open spec fn cells_align_with_slot_seq(
    cells: Seq<Arc<AuthorityCell>>,
    slots: Seq<(ObjId, SeqNum)>,
) -> bool {
    &&& slots.len() <= cells.len()
    &&& forall|i: int| #![auto] 0 <= i < slots.len() ==> cells[i].slot() == slots[i]
}

pub(crate) open spec fn cells_align_with_auth_ids(
    cells: Seq<Arc<AuthorityCell>>,
    slots: Seq<(ObjId, SeqNum)>,
    auth_ids: Map<ObjId, int>,
) -> bool {
    &&& cells_align_with_slot_seq(cells, slots)
    &&& forall|i: int|
        #![auto]
        0 <= i < slots.len() ==> auth_ids.contains_key(slots[i].0) && cells[i].auth_id()
            == auth_ids[slots[i].0]
}

pub(crate) open spec fn take_caps_align_with_auth_ids(
    caps: Seq<TakeCap>,
    slots: Seq<(ObjId, SeqNum)>,
    auth_ids: Map<ObjId, int>,
) -> bool {
    &&& caps.len() == slots.len()
    &&& forall|i: int|
        #![auto]
        0 <= i < slots.len() ==> auth_ids.contains_key(slots[i].0) && caps[i].slot() == slots[i]
            && caps[i].auth_id() == auth_ids[slots[i].0]
}

pub(crate) open spec fn publish_caps_align_with_auth_ids(
    caps: Seq<PublishCap>,
    slots: Seq<(ObjId, SeqNum)>,
    auth_ids: Map<ObjId, int>,
) -> bool {
    &&& caps.len() == slots.len()
    &&& forall|i: int|
        #![auto]
        0 <= i < slots.len() ==> auth_ids.contains_key(slots[i].0) && caps[i].slot() == slots[i]
            && caps[i].auth_id() == auth_ids[slots[i].0]
}

pub(crate) open spec fn bundle_caps_match_task(
    bundle: &VerifiedRtExecHandleBundle,
    obj_versions: Seq<(ObjId, SeqNum)>,
    auth_ids: Map<ObjId, int>,
) -> bool {
    &&& take_caps_align_with_auth_ids(
        bundle.prior_take_caps@,
        prior_slot_seq(obj_versions),
        auth_ids,
    )
    &&& publish_caps_align_with_auth_ids(
        bundle.next_publish_caps@,
        next_slot_seq(obj_versions),
        auth_ids,
    )
}

pub(crate) open spec fn permits_align_with_obj_versions(
    permits: Seq<WritePermit>,
    obj_versions: Seq<(ObjId, SeqNum)>,
    invariants: Map<ObjId, ObjInvariant>,
) -> bool {
    &&& permits.len() == obj_versions.len()
    &&& forall|i: int|
        #![auto]
        0 <= i < obj_versions.len() ==> invariants.contains_key(obj_versions[i].0)
            && invariants[obj_versions[i].0].constant().0 == obj_versions[i].0
    &&& forall|i: int| #![auto] 0 <= i < permits.len() ==> permits[i].wf()
    &&& forall|i: int, j: int|
        #![auto]
        0 <= i < j < permits.len() ==> permits[i].obj != permits[j].obj
    &&& write_permit_seq_matches_invariants(task_invariant_seq(invariants, obj_versions), permits)
    &&& forall|i: int| #![auto] 0 <= i < permits.len() ==> permits[i].version() == obj_versions[i].1
}

pub(crate) open spec fn publish_successor_suffix_aligned(
    old_view: Seq<WritePermit>,
    cells: Seq<Arc<AuthorityCell>>,
    start: int,
    permit_seq: Seq<WritePermit>,
    publish_caps: Seq<PublishCap>,
) -> bool {
    &&& 0 <= start <= cells.len()
    &&& permit_seq == old_view.skip(start)
    &&& publish_caps.len() == permit_seq.len()
    &&& start + permit_seq.len() == cells.len()
    &&& forall|j: int| #![auto] 0 <= j < permit_seq.len() ==> permit_seq[j].wf()
    &&& forall|j: int|
        #![auto]
        0 <= j < permit_seq.len() ==> permit_seq[j].obj == cells[start + j].slot().0
            && permit_seq[j].version() == cells[start + j].slot().1
    &&& forall|j: int|
        #![auto]
        0 <= j < publish_caps.len() ==> publish_caps[j].slot() == cells[start + j].slot()
    &&& forall|j: int|
        #![auto]
        0 <= j < publish_caps.len() ==> publish_caps[j].auth_id() == old_view[start + j].auth_id
    &&& forall|j: int|
        #![auto]
        0 <= j < publish_caps.len() ==> publish_caps[j].auth_id() == cells[start + j].auth_id()
}

proof fn lemma_invariants_cover_obj_versions(
    obj_versions: Seq<(ObjId, SeqNum)>,
    invariants: Map<ObjId, ObjInvariant>,
)
    requires
        forall|i: int|
            #![auto]
            0 <= i < obj_versions.len() ==> invariants.contains_key(obj_versions[i].0)
                && invariants[obj_versions[i].0].constant().0 == obj_versions[i].0,
    ensures
        forall|obj: ObjId|
            #![auto]
            obj_versions_write_set(obj_versions).contains(obj) ==> invariants.contains_key(obj)
                && invariants[obj].constant().0 == obj,
{
    assert forall|obj: ObjId|
        #![auto]
        obj_versions_write_set(obj_versions).contains(obj) implies invariants.contains_key(obj)
        && invariants[obj].constant().0 == obj by {
        let i = choose|i: int| 0 <= i < obj_versions.len() && #[trigger] obj_versions[i].0 == obj;
        assert(invariants.contains_key(obj_versions[i].0));
        assert(invariants[obj_versions[i].0].constant().0 == obj_versions[i].0);
    }
}

proof fn lemma_cells_align_with_slot_seq_entry(
    cells: Seq<Arc<AuthorityCell>>,
    slots: Seq<(ObjId, SeqNum)>,
    i: int,
)
    requires
        cells_align_with_slot_seq(cells, slots),
        0 <= i < slots.len(),
    ensures
        cells[i].slot() == slots[i],
{
}

proof fn lemma_cells_align_with_auth_ids_entry(
    cells: Seq<Arc<AuthorityCell>>,
    slots: Seq<(ObjId, SeqNum)>,
    auth_ids: Map<ObjId, int>,
    i: int,
)
    requires
        cells_align_with_auth_ids(cells, slots, auth_ids),
        0 <= i < slots.len(),
    ensures
        cells[i].slot() == slots[i],
        auth_ids.contains_key(slots[i].0),
        cells[i].auth_id() == auth_ids[slots[i].0],
{
}

proof fn lemma_take_caps_align_with_auth_ids_from_seq(
    caps: Seq<TakeCap>,
    slots: Seq<(ObjId, SeqNum)>,
    auth_ids: Map<ObjId, int>,
)
    requires
        forall|i: int| #![auto] 0 <= i < slots.len() ==> auth_ids.contains_key(slots[i].0),
        caps == take_cap_seq_for_slots(slots, auth_ids),
    ensures
        take_caps_align_with_auth_ids(caps, slots, auth_ids),
{
    lemma_take_cap_seq_for_slots_len(slots, auth_ids);
    assert(caps.len() == slots.len());
    assert forall|i: int|
        #![auto]
        0 <= i < slots.len() ==> auth_ids.contains_key(slots[i].0) && caps[i].slot() == slots[i]
            && caps[i].auth_id() == auth_ids[slots[i].0] by {
        if 0 <= i < slots.len() {
            lemma_take_cap_seq_for_slots_entry(slots, auth_ids, i);
            assert(caps[i] == take_cap_seq_for_slots(slots, auth_ids)[i]);
            assert(auth_ids.contains_key(slots[i].0));
            lemma_take_cap_for_slot_fields(slots[i], auth_ids);
        }
    }
}

proof fn lemma_take_caps_align_with_auth_ids_entry(
    caps: Seq<TakeCap>,
    slots: Seq<(ObjId, SeqNum)>,
    auth_ids: Map<ObjId, int>,
    i: int,
)
    requires
        take_caps_align_with_auth_ids(caps, slots, auth_ids),
        0 <= i < caps.len(),
    ensures
        auth_ids.contains_key(slots[i].0),
        caps[i].slot() == slots[i],
        caps[i].auth_id() == auth_ids[slots[i].0],
{
}

proof fn lemma_publish_caps_align_with_auth_ids_from_seq(
    caps: Seq<PublishCap>,
    slots: Seq<(ObjId, SeqNum)>,
    auth_ids: Map<ObjId, int>,
)
    requires
        forall|i: int| #![auto] 0 <= i < slots.len() ==> auth_ids.contains_key(slots[i].0),
        caps == publish_cap_seq_for_slots(slots, auth_ids),
    ensures
        publish_caps_align_with_auth_ids(caps, slots, auth_ids),
{
    lemma_publish_cap_seq_for_slots_len(slots, auth_ids);
    assert(caps.len() == slots.len());
    assert forall|i: int|
        #![auto]
        0 <= i < slots.len() ==> auth_ids.contains_key(slots[i].0) && caps[i].slot() == slots[i]
            && caps[i].auth_id() == auth_ids[slots[i].0] by {
        if 0 <= i < slots.len() {
            lemma_publish_cap_seq_for_slots_entry(slots, auth_ids, i);
            assert(caps[i] == publish_cap_seq_for_slots(slots, auth_ids)[i]);
            assert(auth_ids.contains_key(slots[i].0));
            lemma_publish_cap_for_slot_fields(slots[i], auth_ids);
        }
    }
}

proof fn lemma_publish_caps_align_with_auth_ids_entry(
    caps: Seq<PublishCap>,
    slots: Seq<(ObjId, SeqNum)>,
    auth_ids: Map<ObjId, int>,
    i: int,
)
    requires
        publish_caps_align_with_auth_ids(caps, slots, auth_ids),
        0 <= i < caps.len(),
    ensures
        auth_ids.contains_key(slots[i].0),
        caps[i].slot() == slots[i],
        caps[i].auth_id() == auth_ids[slots[i].0],
{
}

proof fn lemma_exec_bundle_caps_match_task(
    obj_versions: Seq<(ObjId, SeqNum)>,
    auth_ids: Map<ObjId, int>,
    exec_bundle: &VerifiedRtExecHandleBundle,
)
    requires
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
        exec_bundle.prior_take_caps@ == take_cap_seq_for_slots(
            prior_slot_seq(obj_versions),
            auth_ids,
        ),
        exec_bundle.next_publish_caps@ == publish_cap_seq_for_slots(
            next_slot_seq(obj_versions),
            auth_ids,
        ),
    ensures
        bundle_caps_match_task(exec_bundle, obj_versions, auth_ids),
{
    lemma_take_caps_align_with_auth_ids_from_seq(
        exec_bundle.prior_take_caps@,
        prior_slot_seq(obj_versions),
        auth_ids,
    );
    lemma_publish_caps_align_with_auth_ids_from_seq(
        exec_bundle.next_publish_caps@,
        next_slot_seq(obj_versions),
        auth_ids,
    );
}

proof fn lemma_permits_align_with_obj_versions_entry(
    permits: Seq<WritePermit>,
    obj_versions: Seq<(ObjId, SeqNum)>,
    invariants: Map<ObjId, ObjInvariant>,
    i: int,
)
    requires
        permits_align_with_obj_versions(permits, obj_versions, invariants),
        0 <= i < permits.len(),
    ensures
        permits[i].wf(),
        invariants.contains_key(obj_versions[i].0),
        permits[i].obj == obj_versions[i].0,
        permits[i].auth_id == invariants[obj_versions[i].0].constant().1,
        permits[i].version() == obj_versions[i].1,
{
    lemma_invariants_cover_obj_versions(obj_versions, invariants);
    lemma_task_invariant_seq_entry_matches_obj(obj_versions, invariants, i);
    lemma_task_invariant_seq_entry_matches_auth_id(obj_versions, invariants, i);
}

proof fn lemma_task_spec_prefix_wf(obj_versions: Seq<(ObjId, SeqNum)>)
    requires
        task_spec_well_formed(obj_versions),
        obj_versions.len() > 0,
    ensures
        task_spec_well_formed(obj_versions.take(obj_versions.len() - 1)),
{
    let prefix = obj_versions.take(obj_versions.len() - 1);
    assert forall|i: int| #![auto] 0 <= i < prefix.len() implies prefix[i].1.value
        < MAX_VERSION by {
        assert(prefix[i] == obj_versions[i]);
    }
    assert forall|i: int, j: int| #![auto] 0 <= i < j < prefix.len() implies prefix[i].0.id
        != prefix[j].0.id by {
        assert(prefix[i] == obj_versions[i]);
        assert(prefix[j] == obj_versions[j]);
    }
}

proof fn lemma_initial_task_objs_prefix(obj_versions: Seq<(ObjId, SeqNum)>)
    requires
        task_spec_well_formed(obj_versions),
        obj_versions.len() > 0,
    ensures
        if obj_versions[obj_versions.len() - 1].1.value == INITIAL_VERSION {
            initial_task_objs(obj_versions.take(obj_versions.len() - 1)) == initial_task_objs(
                obj_versions,
            ).remove(obj_versions[obj_versions.len() - 1].0)
        } else {
            initial_task_objs(obj_versions.take(obj_versions.len() - 1)) == initial_task_objs(
                obj_versions,
            )
        },
{
    let prefix = obj_versions.take(obj_versions.len() - 1);
    let last = obj_versions[obj_versions.len() - 1];
    assert forall|obj: ObjId|
        #![auto]
        initial_task_objs(prefix).contains(obj) == if last.1.value == INITIAL_VERSION {
            initial_task_objs(obj_versions).remove(last.0).contains(obj)
        } else {
            initial_task_objs(obj_versions).contains(obj)
        } by {
        if initial_task_objs(prefix).contains(obj) {
            let i = choose|i: int|
                0 <= i < prefix.len() && #[trigger] prefix[i].0 == obj && prefix[i].1.value
                    == INITIAL_VERSION;
            assert(prefix[i] == obj_versions[i]);
            if last.1.value == INITIAL_VERSION && obj == last.0 {
                assert(obj_versions[i].0.id == last.0.id);
            }
        } else if initial_task_objs(obj_versions).contains(obj) {
            let i = choose|i: int|
                0 <= i < obj_versions.len() && #[trigger] obj_versions[i].0 == obj
                    && obj_versions[i].1.value == INITIAL_VERSION;
            if i < obj_versions.len() - 1 {
                assert(prefix[i] == obj_versions[i]);
            }
        }
    }
}

proof fn lemma_prior_slot_seq_prefix(obj_versions: Seq<(ObjId, SeqNum)>)
    requires
        obj_versions.len() > 0,
    ensures
        if obj_versions[obj_versions.len() - 1].1.value > INITIAL_VERSION {
            prior_slot_seq(obj_versions) == prior_slot_seq(
                obj_versions.take(obj_versions.len() - 1),
            ).push(obj_versions[obj_versions.len() - 1])
        } else {
            prior_slot_seq(obj_versions) == prior_slot_seq(
                obj_versions.take(obj_versions.len() - 1),
            )
        },
{
    let prefix = obj_versions.take(obj_versions.len() - 1);
    let last = obj_versions[obj_versions.len() - 1];
    if last.1.value > INITIAL_VERSION {
        assert(prior_slot_seq(obj_versions) == prior_slot_seq(prefix).push(last));
    } else {
        assert(prior_slot_seq(obj_versions) == prior_slot_seq(prefix));
    }
}

proof fn lemma_task_invariant_seq_entry_matches_obj(
    obj_versions: Seq<(ObjId, SeqNum)>,
    invariants: Map<ObjId, ObjInvariant>,
    i: int,
)
    requires
        0 <= i < obj_versions.len(),
        forall|obj: ObjId|
            #![auto]
            obj_versions_write_set(obj_versions).contains(obj) ==> invariants.contains_key(obj)
                && invariants[obj].constant().0 == obj,
    ensures
        invariants.contains_key(obj_versions[i].0),
        task_invariant_seq(invariants, obj_versions)[i] == invariants[obj_versions[i].0],
        task_invariant_seq(invariants, obj_versions)[i].constant().0 == obj_versions[i].0,
{
    let obj = obj_versions[i].0;
    assert(obj_versions_write_set(obj_versions).contains(obj)) by {
        assert(exists|j: int| 0 <= j < obj_versions.len() && #[trigger] obj_versions[j].0 == obj);
    }
    assert(invariants.contains_key(obj) && invariants[obj].constant().0 == obj);
    assert(task_invariant_seq(invariants, obj_versions)[i] == invariants[obj]);
}

proof fn lemma_task_invariant_seq_entry_matches_auth_id(
    obj_versions: Seq<(ObjId, SeqNum)>,
    invariants: Map<ObjId, ObjInvariant>,
    i: int,
)
    requires
        0 <= i < obj_versions.len(),
        forall|obj: ObjId|
            #![auto]
            obj_versions_write_set(obj_versions).contains(obj) ==> invariants.contains_key(obj)
                && invariants[obj].constant().0 == obj,
    ensures
        invariants.contains_key(obj_versions[i].0),
        task_invariant_seq(invariants, obj_versions)[i] == invariants[obj_versions[i].0],
        task_invariant_seq(invariants, obj_versions)[i].constant().1 == invariant_auth_ids(
            invariants,
        )[obj_versions[i].0],
{
    let obj = obj_versions[i].0;
    lemma_task_invariant_seq_entry_matches_obj(obj_versions, invariants, i);
    assert(invariant_auth_ids(invariants).contains_key(obj));
    assert(invariant_auth_ids(invariants)[obj] == invariants[obj].constant().1);
}

proof fn lemma_task_invariant_seq_push_last(
    prefix_obj_versions: Seq<(ObjId, SeqNum)>,
    invariants: Map<ObjId, ObjInvariant>,
    last: (ObjId, SeqNum),
)
    requires
        forall|obj: ObjId|
            #![auto]
            obj_versions_write_set(prefix_obj_versions).contains(obj) ==> invariants.contains_key(
                obj,
            ),
        invariants.contains_key(last.0),
    ensures
        task_invariant_seq(invariants, prefix_obj_versions.push(last)) =~= task_invariant_seq(
            invariants,
            prefix_obj_versions,
        ).push(invariants[last.0]),
{
    broadcast use group_seq_axioms;

    let total = prefix_obj_versions.push(last);
    assert forall|i: int| #![auto] 0 <= i < total.len() implies task_invariant_seq(
        invariants,
        total,
    )[i] == task_invariant_seq(invariants, prefix_obj_versions).push(invariants[last.0])[i] by {
        if i < prefix_obj_versions.len() {
            assert(total[i] == prefix_obj_versions[i]);
        }
    }
}

/// Trusted projection: build a positional `Seq<ObjInvariant>` from the map.
///
/// **TCB justification:** `AtomicInvariant` is a tracked (linear) resource and
/// Verus does not allow freely copying a tracked value out of a ghost `Map`
/// into a tracked `Seq`.  This `external_body` bridges that gap by promising
/// the resulting sequence equals the spec-level `task_invariant_seq`.
///
/// The function is sound because each `ObjInvariant` in the map is `Copy` at
/// the ghost level (it is an `AtomicInvariant`, which can be shared), but
/// Verus's linearity checker cannot verify the duplication automatically.
#[verifier::external_body]
proof fn materialize_task_invariant_seq(
    obj_versions: Seq<(ObjId, SeqNum)>,
    invariants: Map<ObjId, ObjInvariant>,
) -> (tracked result: Seq<ObjInvariant>)
    requires
        forall|obj: ObjId|
            obj_versions_write_set(obj_versions).contains(obj) ==> invariants.contains_key(obj),
    ensures
        result == task_invariant_seq(invariants, obj_versions),
{
    panic!("ghost-only trusted invariant projection")
}

proof fn lemma_initial_permit_map_matches_prefix(
    obj_versions: Seq<(ObjId, SeqNum)>,
    invariants: Map<ObjId, ObjInvariant>,
    initial_permits: Map<ObjId, WritePermit>,
    prefix_permits: Map<ObjId, WritePermit>,
)
    requires
        task_spec_well_formed(obj_versions),
        obj_versions.len() > 0,
        initial_permit_map_matches_task(initial_permits, invariants, obj_versions),
        prefix_permits == if obj_versions[obj_versions.len() - 1].1.value == INITIAL_VERSION {
            initial_permits.remove(obj_versions[obj_versions.len() - 1].0)
        } else {
            initial_permits
        },
    ensures
        initial_permit_map_matches_task(
            prefix_permits,
            invariants,
            obj_versions.take(obj_versions.len() - 1),
        ),
{
    let prefix = obj_versions.take(obj_versions.len() - 1);
    let last = obj_versions[obj_versions.len() - 1];

    lemma_initial_task_objs_prefix(obj_versions);

    if last.1.value == INITIAL_VERSION {
        assert(prefix_permits == initial_permits.remove(last.0));
        assert(prefix_permits.dom() == initial_task_objs(prefix));
        assert forall|obj: ObjId|
            #![auto]
            prefix_permits.contains_key(obj) implies invariants.contains_key(obj)
            && invariants[obj].constant().0 == obj && invariants[obj].constant().1
            == prefix_permits[obj].auth_id && prefix_permits[obj].obj == obj
            && prefix_permits[obj].version().value == INITIAL_VERSION
            && prefix_permits[obj].wf() by {
            assert(obj != last.0);
        }
    } else {
        assert(prefix_permits == initial_permits);
        assert(prefix_permits.dom() == initial_task_objs(prefix));
        assert forall|obj: ObjId|
            #![auto]
            prefix_permits.contains_key(obj) implies invariants.contains_key(obj)
            && invariants[obj].constant().0 == obj && invariants[obj].constant().1
            == prefix_permits[obj].auth_id && prefix_permits[obj].obj == obj
            && prefix_permits[obj].version().value == INITIAL_VERSION
            && prefix_permits[obj].wf() by {}
    }
}

proof fn lemma_reassemble_materialized_write_permits(
    prefix_obj_versions: Seq<(ObjId, SeqNum)>,
    invariants: Map<ObjId, ObjInvariant>,
    prefix_result: Seq<WritePermit>,
    last: (ObjId, SeqNum),
    last_permit: WritePermit,
)
    requires
        task_spec_well_formed(prefix_obj_versions.push(last)),
        permits_align_with_obj_versions(prefix_result, prefix_obj_versions, invariants),
        invariants.contains_key(last.0),
        invariants[last.0].constant().0 == last.0,
        last_permit.wf(),
        last_permit.obj == last.0,
        last_permit.auth_id == invariants[last.0].constant().1,
        last_permit.version() == last.1,
    ensures
        permits_align_with_obj_versions(
            prefix_result.push(last_permit),
            prefix_obj_versions.push(last),
            invariants,
        ),
{
    broadcast use group_seq_axioms;

    let total = prefix_obj_versions.push(last);
    let result = prefix_result.push(last_permit);
    lemma_invariants_cover_obj_versions(prefix_obj_versions, invariants);
    lemma_task_invariant_seq_push_last(prefix_obj_versions, invariants, last);

    assert(permits_align_with_obj_versions(result, total, invariants)) by {
        assert(result.len() == total.len());
        assert forall|i: int|
            #![auto]
            0 <= i < total.len() ==> invariants.contains_key(total[i].0)
                && invariants[total[i].0].constant().0 == total[i].0 by {
            if 0 <= i < total.len() {
                if i < prefix_obj_versions.len() {
                    assert(total[i] == prefix_obj_versions[i]);
                } else {
                    assert(total.len() == prefix_obj_versions.len() + 1);
                    assert(i == total.len() - 1);
                    assert(total[i] == last);
                }
            }
        }
        assert forall|i: int| #![auto] 0 <= i < result.len() ==> result[i].wf() by {
            if 0 <= i < result.len() {
                if i < prefix_result.len() {
                    assert(result[i] == prefix_result[i]);
                }
            }
        }
        assert forall|i: int, j: int|
            #![auto]
            0 <= i < j < result.len() ==> result[i].obj != result[j].obj by {
            if 0 <= i < j < result.len() {
                if j < prefix_result.len() {
                    assert(result[i] == prefix_result[i]);
                    assert(result[j] == prefix_result[j]);
                } else if i < prefix_result.len() {
                    lemma_permits_align_with_obj_versions_entry(
                        prefix_result,
                        prefix_obj_versions,
                        invariants,
                        i,
                    );
                    assert(result[i] == prefix_result[i]);
                    assert(result[i].obj == total[i].0);
                    assert(total[j] == last);
                    assert(total[i].0.id != total[j].0.id);
                }
            }
        }
        assert(write_permit_seq_matches_invariants(task_invariant_seq(invariants, total), result))
            by {
            assert forall|i: int|
                #![auto]
                0 <= i < result.len() ==> result[i].obj == task_invariant_seq(
                    invariants,
                    total,
                )[i].constant().0 && result[i].auth_id == task_invariant_seq(
                    invariants,
                    total,
                )[i].constant().1 by {
                if 0 <= i < result.len() {
                    if i < prefix_result.len() {
                        lemma_permits_align_with_obj_versions_entry(
                            prefix_result,
                            prefix_obj_versions,
                            invariants,
                            i,
                        );
                        assert(result[i] == prefix_result[i]);
                        assert(task_invariant_seq(invariants, total)[i] == task_invariant_seq(
                            invariants,
                            prefix_obj_versions,
                        )[i]);
                    } else {
                        assert(i == result.len() - 1);
                        assert(result[i] == last_permit);
                        assert(task_invariant_seq(invariants, total)[i] == invariants[last.0]);
                    }
                }
            }
        }
        assert forall|i: int|
            #![auto]
            0 <= i < result.len() ==> result[i].version() == total[i].1 by {
            if 0 <= i < result.len() {
                if i < prefix_result.len() {
                    assert(result[i] == prefix_result[i]);
                    assert(total[i] == prefix_obj_versions[i]);
                } else {
                    assert(i == result.len() - 1);
                    assert(result[i] == last_permit);
                    assert(total[i] == last);
                }
            }
        }
    }
}

fn materialize_open_invariant_credits(len: usize) -> (result: Tracked<Seq<OpenInvariantCredit>>)
    ensures
        result@.len() == len,
    decreases len,
{
    if len == 0 {
        let tracked result = Seq::<OpenInvariantCredit>::tracked_empty();
        Tracked(result)
    } else {
        let Tracked(mut prefix) = materialize_open_invariant_credits(len - 1);
        let Tracked(credit) = create_open_invariant_credit();
        proof {
            prefix.tracked_push(credit);
        }
        Tracked(prefix)
    }
}

fn materialize_cell_invariants(cells: &Vec<Arc<AuthorityCell>>) -> (result: Tracked<
    Seq<&CellInvariant>,
>)
    ensures
        result@.len() == cells.len(),
        forall|i: int|
            #![auto]
            0 <= i < result@.len() ==> result@[i].constant().0 == cells[i].slot().0
                && result@[i].constant().1 == cells[i].slot().1 && result@[i].constant().2
                == cells[i].auth_id(),
{
    let tracked mut result = Seq::<&CellInvariant>::tracked_empty();
    let mut i = 0usize;
    while i < cells.len()
        invariant
            i <= cells.len(),
            result.len() == i,
            forall|j: int|
                #![auto]
                0 <= j < result.len() ==> result[j].constant().0 == cells[j].slot().0
                    && result[j].constant().1 == cells[j].slot().1 && result[j].constant().2
                    == cells[j].auth_id(),
        decreases cells.len() - i,
    {
        let Tracked(inv) = cells[i].borrow_inv();
        proof {
            result.tracked_push(inv);
        }
        i += 1;
    }
    Tracked(result)
}

proof fn materialize_task_write_permits_rec(
    obj_versions: Seq<(ObjId, SeqNum)>,
    invariants: Map<ObjId, ObjInvariant>,
    tracked initial_permits: Map<ObjId, WritePermit>,
    prior_cells: &Vec<Arc<AuthorityCell>>,
    tracked prior_take_caps: Seq<TakeCap>,
    tracked prior_credits: Seq<OpenInvariantCredit>,
    tracked prior_invs: Seq<&CellInvariant>,
) -> (tracked result: Seq<WritePermit>)
    requires
        task_spec_well_formed(obj_versions),
        forall|i: int|
            #![auto]
            0 <= i < obj_versions.len() ==> obj_versions[i].1.value >= INITIAL_VERSION,
        forall|obj: ObjId|
            #![auto]
            obj_versions_write_set(obj_versions).contains(obj) ==> invariants.contains_key(obj)
                && invariants[obj].constant().0 == obj,
        initial_permit_map_matches_task(initial_permits, invariants, obj_versions),
        cells_align_with_auth_ids(
            prior_cells@,
            prior_slot_seq(obj_versions),
            invariant_auth_ids(invariants),
        ),
        take_caps_align_with_auth_ids(
            prior_take_caps,
            prior_slot_seq(obj_versions),
            invariant_auth_ids(invariants),
        ),
        prior_credits.len() == prior_slot_seq(obj_versions).len(),
        prior_invs.len() == prior_slot_seq(obj_versions).len(),
        forall|i: int|
            #![auto]
            0 <= i < prior_invs.len() ==> prior_invs[i].constant() == (
                prior_slot_seq(obj_versions)[i].0,
                prior_slot_seq(obj_versions)[i].1,
                invariant_auth_ids(invariants)[prior_slot_seq(obj_versions)[i].0],
            ),
    ensures
        permits_align_with_obj_versions(result, obj_versions, invariants),
    decreases obj_versions.len(),
    opens_invariants any
{
    if obj_versions.len() == 0 {
        let tracked result = Seq::<WritePermit>::tracked_empty();
        assert(permits_align_with_obj_versions(result, obj_versions, invariants));
        result
    } else {
        let prefix = obj_versions.take(obj_versions.len() - 1);
        let last = obj_versions[obj_versions.len() - 1];
        let ghost prior_prefix_idx = prior_slot_seq(prefix).len() as int;
        let ghost auth_ids = invariant_auth_ids(invariants);

        lemma_task_spec_prefix_wf(obj_versions);
        lemma_prior_slot_seq_prefix(obj_versions);

        assert forall|obj: ObjId|
            #![auto]
            obj_versions_write_set(prefix).contains(obj) implies invariants.contains_key(obj)
            && invariants[obj].constant().0 == obj by {
            let i = choose|i: int| 0 <= i < prefix.len() && #[trigger] prefix[i].0 == obj;
            assert(prefix[i] == obj_versions[i]);
            assert(obj_versions_write_set(obj_versions).contains(obj));
        }
        assert forall|i: int| #![auto] 0 <= i < prefix.len() implies prefix[i].1.value
            >= INITIAL_VERSION by {
            assert(prefix[i] == obj_versions[i]);
        }
        assert(cells_align_with_auth_ids(prior_cells@, prior_slot_seq(prefix), auth_ids)) by {
            broadcast use group_seq_axioms;

            assert(cells_align_with_slot_seq(prior_cells@, prior_slot_seq(prefix))) by {
                assert(prior_slot_seq(prefix).len() <= prior_cells.len());
                assert forall|i: int|
                    #![auto]
                    0 <= i < prior_slot_seq(prefix).len() ==> prior_cells[i].slot()
                        == prior_slot_seq(prefix)[i] by {
                    if 0 <= i < prior_slot_seq(prefix).len() {
                        assert(i < prior_slot_seq(obj_versions).len()) by {
                            if last.1.value > INITIAL_VERSION {
                                assert(prior_slot_seq(obj_versions) == prior_slot_seq(prefix).push(
                                    last,
                                ));
                                assert(prior_slot_seq(obj_versions).len() == prior_slot_seq(
                                    prefix,
                                ).len() + 1);
                            } else {
                                assert(prior_slot_seq(obj_versions) == prior_slot_seq(prefix));
                            }
                        }
                        lemma_cells_align_with_slot_seq_entry(
                            prior_cells@,
                            prior_slot_seq(obj_versions),
                            i,
                        );
                        assert(0 <= i < prior_cells.len());
                        assert(prior_cells@[i] == prior_cells[i]);
                        assert(prior_cells[i].slot() == prior_slot_seq(obj_versions)[i]);
                        if last.1.value > INITIAL_VERSION {
                            assert(prior_slot_seq(obj_versions) == prior_slot_seq(prefix).push(
                                last,
                            ));
                            assert(prior_slot_seq(obj_versions)[i] == prior_slot_seq(prefix).push(
                                last,
                            )[i]);
                            assert(0 <= i < prior_slot_seq(prefix).len());
                            assert(prior_slot_seq(prefix).push(last)[i] == prior_slot_seq(
                                prefix,
                            )[i]);
                        } else {
                            assert(prior_slot_seq(obj_versions) == prior_slot_seq(prefix));
                        }
                    }
                }
            }
            assert forall|i: int|
                #![auto]
                0 <= i < prior_slot_seq(prefix).len() ==> auth_ids.contains_key(
                    prior_slot_seq(prefix)[i].0,
                ) && prior_cells[i].auth_id() == auth_ids[prior_slot_seq(prefix)[i].0] by {
                if 0 <= i < prior_slot_seq(prefix).len() {
                    lemma_cells_align_with_auth_ids_entry(
                        prior_cells@,
                        prior_slot_seq(obj_versions),
                        auth_ids,
                        i,
                    );
                    if last.1.value > INITIAL_VERSION {
                        assert(prior_slot_seq(obj_versions) == prior_slot_seq(prefix).push(last));
                        assert(prior_slot_seq(obj_versions)[i] == prior_slot_seq(prefix).push(
                            last,
                        )[i]);
                        assert(prior_slot_seq(prefix).push(last)[i] == prior_slot_seq(prefix)[i]);
                    } else {
                        assert(prior_slot_seq(obj_versions) == prior_slot_seq(prefix));
                    }
                }
            }
        }

        let tracked mut prefix_initial_permits = initial_permits;
        let ghost all_initial_permits = initial_permits;
        let tracked mut prefix_take_caps = prior_take_caps;
        let tracked mut prefix_credits = prior_credits;
        let tracked mut prefix_invs = prior_invs;
        let tracked last_permit = if last.1.value == INITIAL_VERSION {
            let tracked permit = prefix_initial_permits.tracked_remove(last.0);
            assert(all_initial_permits.contains_key(last.0));
            assert(permit.version() == last.1);
            permit
        } else {
            assert(prior_slot_seq(obj_versions) == prior_slot_seq(prefix).push(last)) by {
                assert(last.1.value >= INITIAL_VERSION);
                assert(last.1.value != INITIAL_VERSION);
            }
            assert(prior_prefix_idx == prior_slot_seq(prefix).len());
            assert(prior_prefix_idx < prior_slot_seq(obj_versions).len());
            lemma_cells_align_with_slot_seq_entry(
                prior_cells@,
                prior_slot_seq(obj_versions),
                prior_prefix_idx,
            );
            lemma_cells_align_with_auth_ids_entry(
                prior_cells@,
                prior_slot_seq(obj_versions),
                auth_ids,
                prior_prefix_idx,
            );
            assert(prior_cells[prior_prefix_idx].slot() == prior_slot_seq(
                obj_versions,
            )[prior_prefix_idx]);
            assert(prior_slot_seq(obj_versions)[prior_prefix_idx] == last);
            assert(prior_take_caps.len() == prior_slot_seq(obj_versions).len());
            let tracked take_cap = prefix_take_caps.tracked_pop();
            assert(take_cap == prior_take_caps[prior_take_caps.len() - 1]);
            assert(take_cap.slot() == last);
            // Bridge the two auth-id representations:
            // `take_caps_align_with_auth_ids` gives `take_cap.auth_id() ==
            // auth_ids[last.0]`, and `auth_ids == invariant_auth_ids(invariants)`
            // gives `auth_ids[last.0] == invariants[last.0].constant().1`.
            assert(take_cap.auth_id() == invariants[last.0].constant().1);
            assert(prior_cells[prior_prefix_idx].auth_id() == auth_ids[last.0]);
            let tracked credit = prefix_credits.tracked_pop();
            let tracked inv = prefix_invs.tracked_pop();
            assert(inv.constant() == (last.0, last.1, auth_ids[last.0]));
            prior_cells[prior_prefix_idx].take_waited_permit(take_cap, inv, credit)
        };
        if last.1.value == INITIAL_VERSION {
            assert(prefix_take_caps == prior_take_caps);
            assert(prefix_credits == prior_credits);
            assert(prefix_invs == prior_invs);
            assert(prior_slot_seq(obj_versions) == prior_slot_seq(prefix));
            assert(take_caps_align_with_auth_ids(
                prefix_take_caps,
                prior_slot_seq(prefix),
                auth_ids,
            ));
            assert(prefix_credits.len() == prior_slot_seq(prefix).len());
            assert(prefix_invs.len() == prior_slot_seq(prefix).len());
            assert forall|i: int|
                #![auto]
                0 <= i < prefix_invs.len() ==> prefix_invs[i].constant() == (
                    prior_slot_seq(prefix)[i].0,
                    prior_slot_seq(prefix)[i].1,
                    auth_ids[prior_slot_seq(prefix)[i].0],
                ) by {
                if 0 <= i < prefix_invs.len() {
                    assert(prefix_invs.len() == prior_invs.len());
                    assert(0 <= i < prior_invs.len());
                    assert(prefix_invs[i] == prior_invs[i]);
                }
            }
        } else {
            assert(prefix_take_caps == prior_take_caps.take(prior_take_caps.len() - 1));
            assert(prefix_credits == prior_credits.take(prior_credits.len() - 1));
            assert(prefix_invs == prior_invs.take(prior_invs.len() - 1));
            assert(prior_slot_seq(obj_versions) == prior_slot_seq(prefix).push(last));
            assert(prior_take_caps.len() - 1 == prior_slot_seq(prefix).len());
            assert(prior_credits.len() - 1 == prior_slot_seq(prefix).len());
            assert(prior_invs.len() - 1 == prior_slot_seq(prefix).len());
            assert(take_caps_align_with_auth_ids(
                prefix_take_caps,
                prior_slot_seq(prefix),
                auth_ids,
            )) by {
                assert(prefix_take_caps.len() == prior_slot_seq(prefix).len());
                assert forall|i: int|
                    #![auto]
                    0 <= i < prefix_take_caps.len() ==> auth_ids.contains_key(
                        prior_slot_seq(prefix)[i].0,
                    ) && prefix_take_caps[i].slot() == prior_slot_seq(prefix)[i]
                        && prefix_take_caps[i].auth_id() == auth_ids[prior_slot_seq(
                        prefix,
                    )[i].0] by {
                    if 0 <= i < prefix_take_caps.len() {
                        assert(prefix_take_caps[i] == prior_take_caps[i]);
                        assert(prior_slot_seq(obj_versions)[i] == prior_slot_seq(prefix).push(
                            last,
                        )[i]);
                        assert(prior_slot_seq(prefix).push(last)[i] == prior_slot_seq(prefix)[i]);
                        lemma_take_caps_align_with_auth_ids_entry(
                            prior_take_caps,
                            prior_slot_seq(obj_versions),
                            auth_ids,
                            i,
                        );
                    }
                }
            }
            assert forall|i: int|
                #![auto]
                0 <= i < prefix_invs.len() ==> prefix_invs[i].constant() == (
                    prior_slot_seq(prefix)[i].0,
                    prior_slot_seq(prefix)[i].1,
                    auth_ids[prior_slot_seq(prefix)[i].0],
                ) by {
                if 0 <= i < prefix_invs.len() {
                    broadcast use group_seq_axioms;

                    assert(prefix_invs.len() == prior_invs.len() - 1);
                    assert(0 <= i < prior_invs.len() - 1);
                    assert(prefix_invs[i] == prior_invs.take(prior_invs.len() - 1)[i]);
                    assert(prior_invs.take(prior_invs.len() - 1)[i] == prior_invs[i]);
                    assert(prior_slot_seq(obj_versions)[i] == prior_slot_seq(prefix).push(last)[i]);
                    assert(0 <= i < prior_slot_seq(prefix).len());
                    assert(prior_slot_seq(prefix).push(last)[i] == prior_slot_seq(prefix)[i]);
                }
            }
        }

        lemma_initial_permit_map_matches_prefix(
            obj_versions,
            invariants,
            all_initial_permits,
            prefix_initial_permits,
        );
        let tracked mut result = materialize_task_write_permits_rec(
            prefix,
            invariants,
            prefix_initial_permits,
            prior_cells,
            prefix_take_caps,
            prefix_credits,
            prefix_invs,
        );
        let ghost prefix_result = result;
        result.tracked_push(last_permit);
        assert(result == prefix_result.push(last_permit));
        lemma_reassemble_materialized_write_permits(
            prefix,
            invariants,
            prefix_result,
            last,
            last_permit,
        );
        result
    }
}

fn publish_successor_cells(
    cells: &Vec<Arc<AuthorityCell>>,
    Ghost(slot_seq): Ghost<Seq<(ObjId, SeqNum)>>,
    Ghost(invariants): Ghost<Map<ObjId, ObjInvariant>>,
    Tracked(publish_caps): Tracked<Seq<PublishCap>>,
    permits: WritePermitList,
)
    requires
        cells.len() == slot_seq.len(),
        cells_align_with_auth_ids(cells@, slot_seq, invariant_auth_ids(invariants)),
        publish_caps_align_with_auth_ids(publish_caps, slot_seq, invariant_auth_ids(invariants)),
        permits_align_with_obj_versions(permits.view(), slot_seq, invariants),
{
    let ghost auth_ids = invariant_auth_ids(invariants);
    let ghost old_view = permits.view();
    proof {
        assert forall|i: int| #![auto] 0 <= i < old_view.len() ==> old_view[i].wf() by {
            if 0 <= i < old_view.len() {
                lemma_permits_align_with_obj_versions_entry(old_view, slot_seq, invariants, i);
            }
        }
        assert forall|i: int|
            #![auto]
            0 <= i < old_view.len() ==> old_view[i].obj == cells[i].slot().0
                && old_view[i].version() == cells[i].slot().1 && old_view[i].auth_id
                == cells[i].auth_id() by {
            if 0 <= i < old_view.len() {
                lemma_permits_align_with_obj_versions_entry(old_view, slot_seq, invariants, i);
                lemma_cells_align_with_auth_ids_entry(cells@, slot_seq, auth_ids, i);
            }
        }
        assert forall|i: int|
            #![auto]
            0 <= i < publish_caps.len() ==> publish_caps[i].slot() == cells[i].slot() by {
            if 0 <= i < publish_caps.len() {
                lemma_publish_caps_align_with_auth_ids_entry(publish_caps, slot_seq, auth_ids, i);
                lemma_cells_align_with_auth_ids_entry(cells@, slot_seq, auth_ids, i);
            }
        }
        assert forall|i: int|
            #![auto]
            0 <= i < publish_caps.len() ==> publish_caps[i].auth_id() == old_view[i].auth_id
                && publish_caps[i].auth_id() == cells[i].auth_id() by {
            if 0 <= i < publish_caps.len() {
                lemma_publish_caps_align_with_auth_ids_entry(publish_caps, slot_seq, auth_ids, i);
                lemma_cells_align_with_auth_ids_entry(cells@, slot_seq, auth_ids, i);
                assert(auth_ids[slot_seq[i].0] == old_view[i].auth_id) by {
                    lemma_permits_align_with_obj_versions_entry(old_view, slot_seq, invariants, i);
                }
            }
        }
    }
    let cell_len = cells.len();
    let WritePermitList { len: _, permits: Tracked(mut permit_seq) } = permits;
    let tracked mut publish_cap_seq = publish_caps;
    proof {
        assert(permit_seq == old_view);
        assert(old_view.len() == slot_seq.len());
        assert(publish_cap_seq.len() == slot_seq.len());
        assert(publish_successor_suffix_aligned(old_view, cells@, 0, permit_seq, publish_cap_seq))
            by {
            broadcast use group_seq_axioms;

            assert(0 <= 0 <= cells@.len());
            assert(old_view.skip(0) == old_view);
            assert(permit_seq == old_view.skip(0));
            assert(publish_cap_seq.len() == permit_seq.len());
            assert(0 + permit_seq.len() == cells@.len());
            assert forall|j: int| #![auto] 0 <= j < permit_seq.len() implies permit_seq[j].wf() by {
                assert(permit_seq[j] == old_view[j]);
            }
            assert forall|j: int| #![auto] 0 <= j < permit_seq.len() implies permit_seq[j].obj
                == cells@[j].slot().0 && permit_seq[j].version() == cells@[j].slot().1 by {
                assert(permit_seq[j] == old_view[j]);
                assert(cells@[j] == cells[j]);
            }
            assert forall|j: int|
                #![auto]
                0 <= j < publish_cap_seq.len() implies publish_cap_seq[j].slot()
                == cells@[j].slot() by {
                assert(cells@[j] == cells[j]);
            }
            assert forall|j: int|
                #![auto]
                0 <= j < publish_cap_seq.len() implies publish_cap_seq[j].auth_id()
                == old_view[j].auth_id by {}
            assert forall|j: int|
                #![auto]
                0 <= j < publish_cap_seq.len() implies publish_cap_seq[j].auth_id()
                == cells@[j].auth_id() by {
                assert(cells@[j] == cells[j]);
            }
        }
    }
    let mut i = 0usize;
    while i < cell_len
        invariant
            i <= cell_len,
            cell_len == old_view.len(),
            cell_len == slot_seq.len(),
            publish_successor_suffix_aligned(
                old_view,
                cells@,
                i as int,
                permit_seq,
                publish_cap_seq,
            ),
        decreases cell_len - i,
    {
        let ghost before = permit_seq;
        let ghost cap_before = publish_cap_seq;
        proof {
            broadcast use group_seq_axioms;

            assert(i < cell_len);
            assert((i as int) < old_view.len());
            assert((i as int) + permit_seq.len() == cells.len());
            assert(permit_seq.len() > 0);
            assert(publish_cap_seq.len() == permit_seq.len());
            assert(publish_cap_seq.len() > 0);
        }
        let tracked permit = permit_seq.tracked_pop_front();
        let tracked publish_cap = publish_cap_seq.tracked_pop_front();
        proof {
            broadcast use group_seq_axioms;

            assert(before == old_view.skip(i as int));
            assert(before.first() == before[0]);
            assert(cap_before.first() == cap_before[0]);
            assert(permit == before.first());
            assert(publish_cap == cap_before.first());
            assert(old_view.skip(i as int)[0] == old_view[i as int]);
            assert(before.first() == old_view[i as int]);
            assert(permit.wf());
            assert(permit.obj == cells[i as int].slot().0);
            assert(permit.version() == cells[i as int].slot().1);
            assert(permit_seq == before.drop_first());
            assert(before.drop_first() == old_view.skip(i as int + 1));
            assert(publish_cap.slot() == cells[i as int].slot());
            assert(publish_cap.auth_id() == permit.auth_id);
            assert(publish_cap.auth_id() == cells[i as int].auth_id());
            assert(publish_cap_seq == cap_before.drop_first());
        }
        cells[i].publish_permit(Tracked(publish_cap), Tracked(permit));
        i += 1;
        proof {
            assert(publish_successor_suffix_aligned(
                old_view,
                cells@,
                i as int,
                permit_seq,
                publish_cap_seq,
            )) by {
                assert(0 <= i as int <= cells@.len());
                assert(permit_seq == old_view.skip(i as int));
                assert(publish_cap_seq.len() == permit_seq.len());
                assert(i as int + permit_seq.len() == cells.len());
                assert forall|j: int|
                    #![auto]
                    0 <= j < permit_seq.len() implies permit_seq[j].wf() by {
                    assert(permit_seq[j] == old_view.skip(i as int)[j]);
                    assert(old_view.skip(i as int)[j] == old_view[i as int + j]);
                }
                assert forall|j: int| #![auto] 0 <= j < permit_seq.len() implies permit_seq[j].obj
                    == cells[i as int + j].slot().0 && permit_seq[j].version() == cells[i as int
                    + j].slot().1 by {
                    assert(permit_seq[j] == old_view.skip(i as int)[j]);
                    assert(old_view.skip(i as int)[j] == old_view[i as int + j]);
                }
                assert forall|j: int|
                    #![auto]
                    0 <= j < publish_cap_seq.len() implies publish_cap_seq[j].slot()
                    == cells[i as int + j].slot() by {
                    assert(0 <= j + 1 < cap_before.len());
                    assert(publish_cap_seq[j] == cap_before.drop_first()[j]);
                    assert(cap_before.drop_first()[j] == cap_before[j + 1]);
                    assert(cap_before[j + 1].slot() == cells[(i - 1) as int + (j + 1)].slot());
                }
                assert forall|j: int|
                    #![auto]
                    0 <= j < publish_cap_seq.len() implies publish_cap_seq[j].auth_id()
                    == old_view[i as int + j].auth_id by {
                    assert(0 <= j + 1 < cap_before.len());
                    assert(publish_cap_seq[j] == cap_before.drop_first()[j]);
                    assert(cap_before.drop_first()[j] == cap_before[j + 1]);
                    assert(cap_before[j + 1].auth_id() == old_view[(i - 1) as int + (j
                        + 1)].auth_id);
                }
                assert forall|j: int|
                    #![auto]
                    0 <= j < publish_cap_seq.len() implies publish_cap_seq[j].auth_id()
                    == cells[i as int + j].auth_id() by {
                    assert(0 <= j + 1 < cap_before.len());
                    assert(publish_cap_seq[j] == cap_before.drop_first()[j]);
                    assert(cap_before.drop_first()[j] == cap_before[j + 1]);
                    assert(cap_before[j + 1].auth_id() == cells[(i - 1) as int + (j
                        + 1)].auth_id());
                }
            }
        }
    }
}

fn register_task_concurrent(
    vdc: &TrustedVdc,
    task_spec: &TaskSpec,
    task_id: TaskId,
    Tracked(vdc_state): Tracked<&mut TrustedVdcState>,
    Tracked(conc_state): Tracked<&mut ConcurrentRtState>,
) -> (result: ConcurrentTaskRegistration)
    requires
        vdc.state_matches(*old(vdc_state)),
        old(vdc_state).allocated_task_ids.contains(task_id),
        task_spec.well_formed(),
        obj_versions_match_registered_view(old(vdc_state).registered, task_spec.view()),
        forall|obj: ObjId|
            #![auto]
            obj_versions_write_set(task_spec.view()).contains(obj) && old(
                vdc_state,
            ).registered.contains_key(obj) ==> old(vdc_state).registered[obj].value < MAX_VERSION,
        old(conc_state).wf(),
        forall|obj: ObjId|
            #![auto]
            obj_versions_write_set(task_spec.view()).contains(obj) ==> old(
                conc_state,
            ).invariants.contains_key(obj),
        pending_take_caps_match_registered(
            old(vdc_state).registered,
            old(vdc_state).pending_take_caps,
            invariant_auth_ids(old(conc_state).invariants),
        ),
        forall|obj: ObjId|
            #![auto]
            initial_task_objs(task_spec.view()).contains(obj) ==> old(
                conc_state,
            ).write_permit_pool.contains_key(obj),
    ensures
        vdc.state_matches(*vdc_state),
        vdc_state.allocated_task_ids == old(vdc_state).allocated_task_ids,
        registered_view_after_verified_rt_registration(
            old(vdc_state).registered,
            vdc_state.registered,
            task_spec.view(),
        ),
        pending_take_caps_match_registered(
            vdc_state.registered,
            vdc_state.pending_take_caps,
            invariant_auth_ids(old(conc_state).invariants),
        ),
        conc_state.wf(),
        conc_state.invariants == old(conc_state).invariants,
        conc_state.write_permit_pool == old(conc_state).write_permit_pool.remove_keys(
            initial_task_objs(task_spec.view()),
        ),
        result.exec_bundle.prior_cells.len() == prior_slot_seq(task_spec.view()).len(),
        result.exec_bundle.next_cells.len() == next_slot_seq(task_spec.view()).len(),
        cells_align_with_auth_ids(
            result.exec_bundle.prior_cells@,
            prior_slot_seq(task_spec.view()),
            invariant_auth_ids(old(conc_state).invariants),
        ),
        cells_align_with_auth_ids(
            result.exec_bundle.next_cells@,
            next_slot_seq(task_spec.view()),
            invariant_auth_ids(old(conc_state).invariants),
        ),
        bundle_caps_match_task(
            &result.exec_bundle,
            task_spec.view(),
            invariant_auth_ids(old(conc_state).invariants),
        ),
        result.task_invariants@ == old(conc_state).invariants,
        result.initial_permits@ == old(conc_state).write_permit_pool.restrict(
            initial_task_objs(task_spec.view()),
        ),
        initial_permit_map_matches_task(
            result.initial_permits@,
            result.task_invariants@,
            task_spec.view(),
        ),
{
    let ghost old_conc_state = *conc_state;
    let ghost initial_objs = initial_task_objs(task_spec.view());
    let ghost auth_ids = invariant_auth_ids(old_conc_state.invariants);
    let exec_bundle = vdc.register_task_bundle_with_state(
        task_id,
        task_spec,
        Ghost(auth_ids),
        Tracked(vdc_state),
    );
    let tracked initial_permits = conc_state.write_permit_pool.tracked_remove_keys(initial_objs);
    let result = ConcurrentTaskRegistration {
        exec_bundle,
        task_invariants: Ghost(old_conc_state.invariants),
        initial_permits: Tracked(initial_permits),
    };
    proof {
        broadcast use group_map_axioms;

        assert(conc_state.wf()) by {
            assert forall|obj: ObjId|
                #![auto]
                conc_state.invariants.contains_key(
                    obj,
                ) implies conc_state.invariants[obj].constant().0 == obj by {
                assert(old_conc_state.wf());
            }
            assert forall|obj: ObjId|
                #![auto]
                conc_state.write_permit_pool.contains_key(
                    obj,
                ) implies conc_state.invariants.contains_key(obj)
                && conc_state.invariants[obj].constant().0 == obj
                && conc_state.invariants[obj].constant().1
                == conc_state.write_permit_pool[obj].auth_id
                && conc_state.write_permit_pool[obj].obj == obj
                && conc_state.write_permit_pool[obj].version().value == INITIAL_VERSION
                && conc_state.write_permit_pool[obj].wf() by {
                assert(old_conc_state.write_permit_pool.contains_key(obj));
            }
        }
        assert(initial_permit_map_matches_task(
            result.initial_permits@,
            result.task_invariants@,
            task_spec.view(),
        )) by {
            assert(result.initial_permits@ == old_conc_state.write_permit_pool.restrict(
                initial_objs,
            ));
            assert(result.initial_permits@.dom() == initial_task_objs(task_spec.view())) by {
                assert forall|obj: ObjId|
                    result.initial_permits@.contains_key(obj) == initial_task_objs(
                        task_spec.view(),
                    ).contains(obj) by {
                    if initial_task_objs(task_spec.view()).contains(obj) {
                        assert(old_conc_state.write_permit_pool.contains_key(obj));
                    }
                }
            }
            assert forall|obj: ObjId|
                #![auto]
                result.initial_permits@.contains_key(
                    obj,
                ) implies result.task_invariants@.contains_key(obj)
                && result.task_invariants@[obj].constant().0 == obj
                && result.task_invariants@[obj].constant().1 == result.initial_permits@[obj].auth_id
                && result.initial_permits@[obj].obj == obj
                && result.initial_permits@[obj].version().value == INITIAL_VERSION
                && result.initial_permits@[obj].wf() by {
                assert(old_conc_state.write_permit_pool.contains_key(obj));
            }
        }
        assert(cells_align_with_auth_ids(
            result.exec_bundle.prior_cells@,
            prior_slot_seq(task_spec.view()),
            auth_ids,
        )) by {
            assert(cells_align_with_slot_seq(
                result.exec_bundle.prior_cells@,
                prior_slot_seq(task_spec.view()),
            )) by {
                assert(prior_slot_seq(task_spec.view()).len()
                    <= result.exec_bundle.prior_cells.len());
                assert forall|i: int|
                    #![auto]
                    0 <= i < prior_slot_seq(task_spec.view()).len()
                        ==> result.exec_bundle.prior_cells[i].slot() == prior_slot_seq(
                        task_spec.view(),
                    )[i] by {}
            }
            assert forall|i: int|
                #![auto]
                0 <= i < prior_slot_seq(task_spec.view()).len() ==> auth_ids.contains_key(
                    prior_slot_seq(task_spec.view())[i].0,
                ) && result.exec_bundle.prior_cells[i].auth_id() == auth_ids[prior_slot_seq(
                    task_spec.view(),
                )[i].0] by {}
        }
        assert(cells_align_with_auth_ids(
            result.exec_bundle.next_cells@,
            next_slot_seq(task_spec.view()),
            auth_ids,
        )) by {
            assert(cells_align_with_slot_seq(
                result.exec_bundle.next_cells@,
                next_slot_seq(task_spec.view()),
            )) by {
                assert(next_slot_seq(task_spec.view()).len()
                    <= result.exec_bundle.next_cells.len());
                assert forall|i: int|
                    #![auto]
                    0 <= i < next_slot_seq(task_spec.view()).len()
                        ==> result.exec_bundle.next_cells[i].slot() == next_slot_seq(
                        task_spec.view(),
                    )[i] by {}
            }
            assert forall|i: int|
                #![auto]
                0 <= i < next_slot_seq(task_spec.view()).len() ==> auth_ids.contains_key(
                    next_slot_seq(task_spec.view())[i].0,
                ) && result.exec_bundle.next_cells[i].auth_id() == auth_ids[next_slot_seq(
                    task_spec.view(),
                )[i].0] by {}
        }
        lemma_exec_bundle_caps_match_task(task_spec.view(), auth_ids, &result.exec_bundle);
    }
    result
}

/// Worker function executed on the thread pool with concurrent ghost commit.
fn run_registered_task_concurrent<
    S: CommitStore + 'static,
    F: FnOnce(&StoreHandle<S, ReadOnly>) -> (T, Vec<(ObjId, S::Value)>) + Send + 'static,
    T: Send + 'static,
>(
    store: Arc<StoreHandle<S, ReadWrite>>,
    vdc: Arc<TrustedVdc>,
    task_id: TaskId,
    obj_versions: Vec<(ObjId, SeqNum)>,
    exec_bundle: VerifiedRtExecHandleBundle,
    Ghost(task_invariants): Ghost<Map<ObjId, ObjInvariant>>,
    Tracked(initial_permits): Tracked<Map<ObjId, WritePermit>>,
    body: F,
) -> (value: T)
    requires
        vdc.well_formed(),
        task_spec_well_formed(obj_versions@),
        forall|obj: ObjId|
            #![auto]
            obj_versions_write_set(obj_versions@).contains(obj) ==> task_invariants.contains_key(
                obj,
            ) && task_invariants[obj].constant().0 == obj,
        forall|i: int|
            #![auto]
            0 <= i < obj_versions@.len() ==> obj_versions@[i].1.value >= INITIAL_VERSION,
        initial_permit_map_matches_task(initial_permits, task_invariants, obj_versions@),
        exec_bundle.prior_cells.len() == prior_slot_seq(obj_versions@).len(),
        exec_bundle.next_cells.len() == next_slot_seq(obj_versions@).len(),
        cells_align_with_auth_ids(
            exec_bundle.prior_cells@,
            prior_slot_seq(obj_versions@),
            invariant_auth_ids(task_invariants),
        ),
        cells_align_with_auth_ids(
            exec_bundle.next_cells@,
            next_slot_seq(obj_versions@),
            invariant_auth_ids(task_invariants),
        ),
        bundle_caps_match_task(&exec_bundle, obj_versions@, invariant_auth_ids(task_invariants)),
{
    let ghost bundle_prior_take_caps = exec_bundle.prior_take_caps@;
    let ghost bundle_next_publish_caps = exec_bundle.next_publish_caps@;
    let ghost auth_ids = invariant_auth_ids(task_invariants);
    proof {
        assert(take_caps_align_with_auth_ids(
            bundle_prior_take_caps,
            prior_slot_seq(obj_versions@),
            auth_ids,
        ));
        assert(publish_caps_align_with_auth_ids(
            bundle_next_publish_caps,
            next_slot_seq(obj_versions@),
            auth_ids,
        ));
        assert forall|obj: ObjId|
            #![auto]
            obj_versions_write_set(obj_versions@).contains(obj) implies auth_ids[obj]
            == task_invariants[obj].constant().1 by {}
    }
    let VerifiedRtExecHandleBundle {
        prior_cells,
        next_cells,
        prior_take_caps: Tracked(prior_take_caps),
        next_publish_caps: Tracked(next_publish_caps),
    } = exec_bundle;
    let ghost worker_prior_take_caps = prior_take_caps;
    let ghost worker_next_publish_caps = next_publish_caps;
    proof {
        assert(worker_prior_take_caps == bundle_prior_take_caps);
        assert(worker_next_publish_caps == bundle_next_publish_caps);
        assert(cells_align_with_auth_ids(prior_cells@, prior_slot_seq(obj_versions@), auth_ids));
        assert(cells_align_with_auth_ids(next_cells@, next_slot_seq(obj_versions@), auth_ids));
        assert(take_caps_align_with_auth_ids(
            worker_prior_take_caps,
            prior_slot_seq(obj_versions@),
            auth_ids,
        ));
        assert(publish_caps_align_with_auth_ids(
            worker_next_publish_caps,
            next_slot_seq(obj_versions@),
            auth_ids,
        ));
    }
    wait_on_prior_cells_untyped(&prior_cells);

    if prior_cells.len() > 0 {
        vdc.remove_prior(&obj_versions);
    }
    let (value, write_data) = invoke_task_body_with_store(&*store, body);
    let Tracked(prior_credits) = materialize_open_invariant_credits(prior_cells.len());
    let Tracked(prior_invs) = materialize_cell_invariants(&prior_cells);
    proof {
        assert(prior_credits.len() == prior_slot_seq(obj_versions@).len());
        assert(prior_invs.len() == prior_slot_seq(obj_versions@).len());
        assert forall|i: int|
            #![auto]
            0 <= i < prior_invs.len() ==> prior_invs[i].constant() == (
                prior_slot_seq(obj_versions@)[i].0,
                prior_slot_seq(obj_versions@)[i].1,
                auth_ids[prior_slot_seq(obj_versions@)[i].0],
            ) by {
            if 0 <= i < prior_invs.len() {
                lemma_cells_align_with_auth_ids_entry(
                    prior_cells@,
                    prior_slot_seq(obj_versions@),
                    auth_ids,
                    i,
                );
            }
        }
    }
    let tracked permit_seq = materialize_task_write_permits_rec(
        obj_versions@,
        task_invariants,
        initial_permits,
        &prior_cells,
        prior_take_caps,
        prior_credits,
        prior_invs,
    );
    let tracked invariant_seq = materialize_task_invariant_seq(obj_versions@, task_invariants);
    let permits = WritePermitList { len: obj_versions.len(), permits: Tracked(permit_seq) };
    let ghost old_permits = permits.view();
    proof {
        assert(permits_align_with_obj_versions(old_permits, obj_versions@, task_invariants));
        assert(permits.wf()) by {
            assert(permits.len == permits.view().len());
            assert forall|i: int|
                #![auto]
                0 <= i < permits.view().len() ==> permits.view()[i].wf() by {
                if 0 <= i < permits.view().len() {
                    lemma_permits_align_with_obj_versions_entry(
                        old_permits,
                        obj_versions@,
                        task_invariants,
                        i,
                    );
                }
            }
            assert forall|i: int, j: int|
                #![auto]
                0 <= i < j < permits.view().len() ==> permits.view()[i].obj
                    != permits.view()[j].obj by {}
        }
        assert(permits.no_overflow()) by {
            assert forall|i: int|
                #![auto]
                0 <= i < permits.view().len() implies permits.view()[i].version().value
                < MAX_VERSION by {
                if 0 <= i < permits.view().len() {
                    lemma_permits_align_with_obj_versions_entry(
                        old_permits,
                        obj_versions@,
                        task_invariants,
                        i,
                    );
                    assert(obj_versions@[i].1.value < MAX_VERSION);
                }
            }
        }
        assert(invariant_seq == task_invariant_seq(task_invariants, obj_versions@));
        assert(write_permit_seq_matches_invariants(
            task_invariant_seq(task_invariants, obj_versions@),
            old_permits,
        ));
        assert(write_permits_match_invariants(invariant_seq, permits));
    }
    let advanced = commit_effects_concurrent(
        &*store,
        task_id,
        &write_data,
        Tracked(invariant_seq),
        permits,
    );

    proof {
        lemma_next_slot_seq_len(obj_versions@);
        assert(advanced.len == obj_versions.len());
        assert(permits_align_with_obj_versions(
            advanced.view(),
            next_slot_seq(obj_versions@),
            task_invariants,
        )) by {
            assert(advanced.view().len() == next_slot_seq(obj_versions@).len());
            assert forall|i: int|
                #![auto]
                0 <= i < next_slot_seq(obj_versions@).len() ==> task_invariants.contains_key(
                    next_slot_seq(obj_versions@)[i].0,
                ) && task_invariants[next_slot_seq(obj_versions@)[i].0].constant().0
                    == next_slot_seq(obj_versions@)[i].0 by {
                if 0 <= i < next_slot_seq(obj_versions@).len() {
                    lemma_next_slot_seq_entry(obj_versions@, i);
                    assert(task_invariants.contains_key(obj_versions@[i].0));
                    assert(task_invariants[obj_versions@[i].0].constant().0 == obj_versions@[i].0);
                    assert(next_slot_seq(obj_versions@)[i].0 == obj_versions@[i].0);
                }
            }
            assert forall|i: int|
                #![auto]
                0 <= i < advanced.view().len() ==> advanced.view()[i].wf() by {
                assert(advanced.wf());
            }
            assert forall|i: int, j: int|
                #![auto]
                0 <= i < j < advanced.view().len() ==> advanced.view()[i].obj
                    != advanced.view()[j].obj by {
                assert(advanced.wf());
            }
            assert(write_permit_seq_matches_invariants(
                task_invariant_seq(task_invariants, next_slot_seq(obj_versions@)),
                advanced.view(),
            )) by {
                assert forall|i: int|
                    #![auto]
                    0 <= i < advanced.view().len() ==> advanced.view()[i].obj == task_invariant_seq(
                        task_invariants,
                        next_slot_seq(obj_versions@),
                    )[i].constant().0 && advanced.view()[i].auth_id == task_invariant_seq(
                        task_invariants,
                        next_slot_seq(obj_versions@),
                    )[i].constant().1 by {
                    if 0 <= i < advanced.view().len() {
                        lemma_permits_align_with_obj_versions_entry(
                            old_permits,
                            obj_versions@,
                            task_invariants,
                            i,
                        );
                        lemma_next_slot_seq_entry(obj_versions@, i);
                        assert(task_invariant_seq(task_invariants, next_slot_seq(obj_versions@))[i]
                            == task_invariants[next_slot_seq(obj_versions@)[i].0]);
                        assert(advanced.view()[i].obj == old_permits[i].obj);
                        assert(advanced.view()[i].auth_id == old_permits[i].auth_id);
                        assert(next_slot_seq(obj_versions@)[i].0 == obj_versions@[i].0);
                    }
                }
            }
            assert forall|i: int|
                #![auto]
                0 <= i < advanced.view().len() ==> advanced.view()[i].version() == next_slot_seq(
                    obj_versions@,
                )[i].1 by {
                if 0 <= i < advanced.view().len() {
                    lemma_permits_align_with_obj_versions_entry(
                        old_permits,
                        obj_versions@,
                        task_invariants,
                        i,
                    );
                    lemma_next_slot_seq_entry(obj_versions@, i);
                    assert(advanced.view()[i].version() == old_permits[i].version().next_spec());
                }
            }
        }
        assert(publish_caps_align_with_auth_ids(
            worker_next_publish_caps,
            next_slot_seq(obj_versions@),
            auth_ids,
        ));
        assert(cells_align_with_auth_ids(next_cells@, next_slot_seq(obj_versions@), auth_ids));
        assert forall|i: int|
            #![auto]
            0 <= i < next_cells.len() ==> advanced.view()[i].obj == next_cells[i].slot().0
                && advanced.view()[i].version() == next_cells[i].slot().1
                && advanced.view()[i].auth_id == next_cells[i].auth_id() by {
            if 0 <= i < next_cells.len() {
                lemma_cells_align_with_auth_ids_entry(
                    next_cells@,
                    next_slot_seq(obj_versions@),
                    auth_ids,
                    i,
                );
                lemma_next_slot_seq_entry(obj_versions@, i);
                assert(advanced.view()[i].obj == next_slot_seq(obj_versions@)[i].0);
                assert(advanced.view()[i].version() == next_slot_seq(obj_versions@)[i].1);
                assert(next_cells[i].slot() == next_slot_seq(obj_versions@)[i]);
            }
        }
    }
    publish_successor_cells(
        &next_cells,
        Ghost(next_slot_seq(obj_versions@)),
        Ghost(task_invariants),
        Tracked(next_publish_caps),
        advanced,
    );
    value
}

/// Spawn a task onto the verified thread pool with worker-side concurrent commit.
pub fn spawn_task_verified_concurrent<
    S: CommitStore + 'static,
    F: FnOnce(&StoreHandle<S, ReadOnly>) -> (T, Vec<(ObjId, S::Value)>) + Send + 'static,
    T: Send + 'static,
>(
    pool: &TrustedPool,
    store: Arc<StoreHandle<S, ReadWrite>>,
    vdc: Arc<TrustedVdc>,
    task_spec: TaskSpec,
    task_id: TaskId,
    Tracked(vdc_state): Tracked<&mut TrustedVdcState>,
    Tracked(conc_state): Tracked<&mut ConcurrentRtState>,
    body: F,
) -> (result: PoolHandle<T>)
    requires
        vdc.state_matches(*old(vdc_state)),
        old(vdc_state).allocated_task_ids.contains(task_id),
        task_spec.well_formed(),
        obj_versions_match_registered_view(old(vdc_state).registered, task_spec.view()),
        forall|obj: ObjId|
            #![auto]
            obj_versions_write_set(task_spec.view()).contains(obj) && old(
                vdc_state,
            ).registered.contains_key(obj) ==> old(vdc_state).registered[obj].value < MAX_VERSION,
        old(conc_state).wf(),
        forall|obj: ObjId|
            #![auto]
            obj_versions_write_set(task_spec.view()).contains(obj) ==> old(
                conc_state,
            ).invariants.contains_key(obj),
        pending_take_caps_match_registered(
            old(vdc_state).registered,
            old(vdc_state).pending_take_caps,
            invariant_auth_ids(old(conc_state).invariants),
        ),
        forall|obj: ObjId|
            #![auto]
            initial_task_objs(task_spec.view()).contains(obj) ==> old(
                conc_state,
            ).write_permit_pool.contains_key(obj),
    ensures
        vdc.state_matches(*vdc_state),
        vdc_state.allocated_task_ids == old(vdc_state).allocated_task_ids,
        registered_view_after_verified_rt_registration(
            old(vdc_state).registered,
            vdc_state.registered,
            task_spec.view(),
        ),
        pending_take_caps_match_registered(
            vdc_state.registered,
            vdc_state.pending_take_caps,
            invariant_auth_ids(old(conc_state).invariants),
        ),
        conc_state.wf(),
        conc_state.invariants == old(conc_state).invariants,
        conc_state.write_permit_pool == old(conc_state).write_permit_pool.remove_keys(
            initial_task_objs(task_spec.view()),
        ),
{
    let ConcurrentTaskRegistration {
        exec_bundle,
        task_invariants: Ghost(task_invariants),
        initial_permits: Tracked(initial_permits),
    } = register_task_concurrent(
        &vdc,
        &task_spec,
        task_id,
        Tracked(vdc_state),
        Tracked(conc_state),
    );
    proof {
        assert(vdc.state_matches(*vdc_state));
        assert forall|i: int|
            #![auto]
            0 <= i < task_spec.view().len() implies task_spec.view()[i].1.value
            >= INITIAL_VERSION by {
            lemma_registered_match_entry_at_or_after_initial(
                old(vdc_state).registered,
                task_spec.view(),
                i,
            );
            assert(task_spec.view()[i].1 == registered_version_from_view(
                old(vdc_state).registered,
                task_spec.view()[i].0,
            ));
        }
    }
    let obj_versions = task_spec.into_vec();
    let store_clone = store.clone();
    let handle = pool.submit(
        move ||
            run_registered_task_concurrent(
                store_clone,
                vdc,
                task_id,
                obj_versions,
                exec_bundle,
                Ghost(task_invariants),
                Tracked(initial_permits),
                body,
            ),
    );
    handle
}

} // verus!
