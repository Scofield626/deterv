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

use super::pool::{PoolHandle, TrustedPool};
use super::signal::{wait_on_prior_handles_untyped, TrustedNotify};
use super::state::ConcurrentRtState;
use super::vdc::{
    next_slot_seq, obj_versions_match_registered_view, obj_versions_write_set, prior_slot_seq,
    registered_view_after_verified_rt_registration, task_spec_well_formed, TaskSpec, TrustedVdc,
    TrustedVdcState, VerifiedRtExecHandleBundle,
};
use crate::framework::concurrent_boundary::{
    commit_effects_concurrent, write_permit_seq_matches_invariants, write_permits_match_invariants,
};
use crate::framework::concurrent_ghost::{
    write_permit_versions, ObjInvariant, WritePermit, WritePermitList,
};
use crate::framework::store::{CommitStore, ReadOnly, ReadWrite, StoreHandle};
use crate::framework::types::*;
use vstd::map::{group_map_axioms, Map};
use vstd::prelude::*;
use vstd::seq::Seq;
use vstd::set::Set;

verus! {

#[verifier::external_body]
fn invoke_task_body_with_store<
    S: CommitStore + 'static,
    F: FnOnce(&StoreHandle<S, ReadOnly>) -> (T, Vec<(ObjId, S::Value)>) + Send + 'static,
    T: Send + 'static,
>(store: &StoreHandle<S, ReadWrite>, body: F) -> (result: (T, Vec<(ObjId, S::Value)>)) {
    // Safety: ReadOnly and ReadWrite have identical layout (PhantomData marker).
    // The body receives a read-only view; apply() is structurally unavailable.
    #[allow(unsafe_code)]
    let read_only: &StoreHandle<S, ReadOnly> = unsafe {
        &*(store as *const StoreHandle<S, ReadWrite> as *const StoreHandle<S, ReadOnly>)
    };
    body(read_only)
}

pub(crate) struct ConcurrentTaskRegistration {
    exec_bundle: VerifiedRtExecHandleBundle,
    task_invariants: Ghost<Map<ObjId, ObjInvariant>>,
    initial_permits: Tracked<Map<ObjId, WritePermit>>,
}

pub open spec fn initial_task_objs(obj_versions: Seq<(ObjId, SeqNum)>) -> Set<ObjId> {
    // Only first writers consume the coordinator's initial write permit pool. Later
    // versions of the same object are materialized from waited predecessor
    // signal slots by `materialize_task_write_permits_from_waited_handles`.
    Set::new(
        |obj: ObjId|
            exists|i: int|
                0 <= i < obj_versions.len() && obj_versions[i].0 == obj && obj_versions[i].1.value
                    == INITIAL_VERSION,
    )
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
        initial_permits.contains_key(obj) ==> invariants.contains_key(obj)
            && invariants[obj].constant().0 == obj && invariants[obj].constant().1
            == initial_permits[obj].auth_id && initial_permits[obj].obj == obj
            && initial_permits[obj].version().value == INITIAL_VERSION && initial_permits[obj].wf()
}

proof fn lemma_task_invariant_seq_entry_matches_obj(
    obj_versions: Seq<(ObjId, SeqNum)>,
    invariants: Map<ObjId, ObjInvariant>,
    i: int,
)
    requires
        0 <= i < obj_versions.len(),
        forall|obj: ObjId|
            obj_versions_write_set(obj_versions).contains(obj) ==> invariants.contains_key(obj)
                && invariants[obj].constant().0 == obj,
    ensures
        invariants.contains_key(obj_versions[i].0),
        task_invariant_seq(invariants, obj_versions)[i] == invariants[obj_versions[i].0],
        task_invariant_seq(invariants, obj_versions)[i].constant().0 == obj_versions[i].0,
{
    let obj = obj_versions[i].0;
    assert(obj_versions_write_set(obj_versions).contains(obj)) by {
        assert(exists|j: int| 0 <= j < obj_versions.len() && obj_versions[j].0 == obj);
    }
    assert(invariants.contains_key(obj) && invariants[obj].constant().0 == obj);
    assert(task_invariant_seq(invariants, obj_versions)[i] == invariants[obj]);
}

#[verifier::external_body]
proof fn lemma_next_slot_seq_entry(obj_versions: Seq<(ObjId, SeqNum)>, i: int)
    requires
        0 <= i < next_slot_seq(obj_versions).len(),
    ensures
        next_slot_seq(obj_versions)[i].0 == obj_versions[i].0,
        next_slot_seq(obj_versions)[i].1 == obj_versions[i].1.next_spec(),
{
    panic!("ghost-only next-slot projection")
}

#[verifier::external_body]
proof fn lemma_next_slot_seq_len(obj_versions: Seq<(ObjId, SeqNum)>)
    ensures
        next_slot_seq(obj_versions).len() == obj_versions.len(),
{
    panic!("ghost-only next-slot length projection")
}

#[verifier::external_body]
proof fn lemma_write_permit_versions_entry(permits: Seq<WritePermit>, i: int)
    requires
        0 <= i < permits.len(),
        forall|j: int, k: int| 0 <= j < k < permits.len() ==> permits[j].obj != permits[k].obj,
    ensures
        write_permit_versions(permits).contains_key(permits[i].obj),
        write_permit_versions(permits)[permits[i].obj] == permits[i].version(),
{
    panic!("ghost-only write-permit version projection")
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

/// Trusted task-local write-permit materialization after predecessor waits.
///
/// **TCB justification:** The worker owns `initial_permits` from registration
/// and has already waited on every `prior_handle`. The trusted runtime shell is
/// responsible for combining those two sources into the exact per-object
/// `WritePermit` sequence matching `obj_versions`.
///
/// This keeps the trusted boundary narrow and explicit: the runtime constructs
/// the task-local permit bundle, while the framework still verifies the
/// subsequent commit of each permit.
#[verifier::external_body]
proof fn materialize_task_write_permits_from_waited_handles(
    obj_versions: Seq<(ObjId, SeqNum)>,
    invariants: Map<ObjId, ObjInvariant>,
    initial_permits: Map<ObjId, WritePermit>,
    prior_handles: &Vec<Arc<TrustedNotify>>,
) -> (tracked result: Seq<WritePermit>)
    requires
        task_spec_well_formed(obj_versions),
        forall|obj: ObjId|
            obj_versions_write_set(obj_versions).contains(obj) ==> invariants.contains_key(obj)
                && invariants[obj].constant().0 == obj,
        initial_permit_map_matches_task(initial_permits, invariants, obj_versions),
        prior_handles.len() == prior_slot_seq(obj_versions).len(),
        forall|i: int|
            0 <= i < prior_handles.len() ==> prior_handles[i].slot() == prior_slot_seq(
                obj_versions,
            )[i],
    ensures
        result.len() == obj_versions.len(),
        forall|i: int| 0 <= i < result.len() ==> result[i].wf(),
        forall|i: int, j: int| 0 <= i < j < result.len() ==> result[i].obj != result[j].obj,
        write_permit_seq_matches_invariants(task_invariant_seq(invariants, obj_versions), result),
        forall|i: int| 0 <= i < result.len() ==> result[i].obj == obj_versions[i].0,
        forall|i: int| 0 <= i < result.len() ==> result[i].version() == obj_versions[i].1,
{
    panic!("ghost-only trusted write permit materialization")
}

/// Trusted successor notification for an advanced write-permit bundle.
///
/// **TCB justification:** The concrete signal remains a plain one-shot wakeup,
/// so the runtime shell is trusted to pair each successor slot with the
/// matching advanced permit in `permits`.
#[verifier::external_body]
fn notify_successors_with_permits(handles: &Vec<Arc<TrustedNotify>>, permits: WritePermitList)
    requires
        permits.wf(),
        handles.len() == permits.len,
        forall|i: int|
            0 <= i < handles.len() ==> permits.objs().contains(handles[i].slot().0)
                && permits.versions().contains_key(handles[i].slot().0)
                && permits.versions()[handles[i].slot().0] == handles[i].slot().1,
{
    let mut i = 0usize;
    while i < handles.len() {
        handles[i].notify_one();
        i += 1;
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
            obj_versions_write_set(task_spec.view()).contains(obj) && old(
                vdc_state,
            ).registered.contains_key(obj) ==> old(vdc_state).registered[obj].value < u64::MAX,
        old(conc_state).wf(),
        forall|obj: ObjId|
            obj_versions_write_set(task_spec.view()).contains(obj) ==> old(
                conc_state,
            ).invariants.contains_key(obj),
        forall|obj: ObjId|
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
        conc_state.wf(),
        conc_state.invariants == old(conc_state).invariants,
        conc_state.write_permit_pool == old(conc_state).write_permit_pool.remove_keys(
            initial_task_objs(task_spec.view()),
        ),
        result.exec_bundle.prior_handles.len() == prior_slot_seq(task_spec.view()).len(),
        result.exec_bundle.next_handles.len() == next_slot_seq(task_spec.view()).len(),
        forall|i: int|
            0 <= i < result.exec_bundle.prior_handles.len()
                ==> result.exec_bundle.prior_handles[i].slot() == prior_slot_seq(
                task_spec.view(),
            )[i],
        forall|i: int|
            0 <= i < result.exec_bundle.next_handles.len()
                ==> result.exec_bundle.next_handles[i].slot() == next_slot_seq(task_spec.view())[i],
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
    let exec_bundle = vdc.register_task_bundle_with_state(task_id, task_spec, Tracked(vdc_state));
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
                conc_state.invariants.contains_key(
                    obj,
                ) implies conc_state.invariants[obj].constant().0 == obj by {
                assert(old_conc_state.wf());
            }
            assert forall|obj: ObjId|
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
            obj_versions_write_set(obj_versions@).contains(obj) ==> task_invariants.contains_key(
                obj,
            ) && task_invariants[obj].constant().0 == obj,
        initial_permit_map_matches_task(initial_permits, task_invariants, obj_versions@),
        exec_bundle.prior_handles.len() == prior_slot_seq(obj_versions@).len(),
        exec_bundle.next_handles.len() == next_slot_seq(obj_versions@).len(),
        forall|i: int|
            0 <= i < exec_bundle.prior_handles.len() ==> exec_bundle.prior_handles[i].slot()
                == prior_slot_seq(obj_versions@)[i],
        forall|i: int|
            0 <= i < exec_bundle.next_handles.len() ==> exec_bundle.next_handles[i].slot()
                == next_slot_seq(obj_versions@)[i],
{
    let VerifiedRtExecHandleBundle { prior_handles, next_handles } = exec_bundle;
    wait_on_prior_handles_untyped(&prior_handles);

    if prior_handles.len() > 0 {
        vdc.remove_prior(&obj_versions);
    }
    let (value, write_data) = invoke_task_body_with_store(&*store, body);
    let tracked permit_seq = materialize_task_write_permits_from_waited_handles(
        obj_versions@,
        task_invariants,
        initial_permits,
        &prior_handles,
    );
    let tracked invariant_seq = materialize_task_invariant_seq(obj_versions@, task_invariants);
    let permits = WritePermitList { len: obj_versions.len(), permits: Tracked(permit_seq) };
    proof {
        assert(permits.wf());
        assert(permits.no_overflow()) by {
            assert forall|i: int|
                0 <= i < permits.view().len() implies permits.view()[i].version().value
                < u64::MAX by {
                assert(permits.view()[i].version() == obj_versions@[i].1);
                assert(obj_versions@[i].1.value < u64::MAX);
            }
        }
        assert(invariant_seq == task_invariant_seq(task_invariants, obj_versions@));
        assert(write_permits_match_invariants(invariant_seq, permits));
        assert forall|i: int| 0 <= i < permits.view().len() implies permits.view()[i].obj
            == obj_versions@[i].0 && permits.view()[i].version() == obj_versions@[i].1 by {
            assert(invariant_seq[i] == task_invariant_seq(task_invariants, obj_versions@)[i]);
            lemma_task_invariant_seq_entry_matches_obj(obj_versions@, task_invariants, i);
            assert(permits.view()[i].obj == invariant_seq[i].constant().0);
        }
    }
    let ghost permit_view = permits.view();
    let ghost permit_len = permit_view.len();
    let ghost permit_objs = permits.objs();
    let ghost permit_versions = permits.versions();
    let advanced = commit_effects_concurrent(
        &*store,
        task_id,
        &write_data,
        Tracked(invariant_seq),
        permits,
    );

    proof {
        lemma_next_slot_seq_len(obj_versions@);
        assert(next_handles.len() == obj_versions@.len());
        assert(advanced.len == obj_versions.len());
        assert(next_handles.len() == advanced.len);
        assert forall|i: int| 0 <= i < next_handles.len() implies advanced.objs().contains(
            next_handles[i].slot().0,
        ) && advanced.versions().contains_key(next_handles[i].slot().0)
            && advanced.versions()[next_handles[i].slot().0] == next_handles[i].slot().1 by {
            assert(0 <= i < obj_versions@.len());
            assert(0 <= i < permit_len);
            let obj = obj_versions@[i].0;
            assert(next_handles[i].slot() == next_slot_seq(obj_versions@)[i]);
            lemma_next_slot_seq_entry(obj_versions@, i);
            assert(next_handles[i].slot().0 == obj);
            assert(permit_view[i].obj == obj);
            lemma_write_permit_versions_entry(permit_view, i);
            assert(permit_objs.contains(obj)) by {
                assert(exists|j: int| 0 <= j < permit_view.len() && permit_view[j].obj == obj) by {
                    let j = i;
                    assert(0 <= j < permit_view.len());
                    assert(permit_view[j].obj == obj);
                }
            }
            assert(advanced.objs().contains(obj));
            assert(permit_versions.contains_key(obj));
            assert(permit_versions[obj] == permit_view[i].version());
            assert(permit_versions[obj].value < u64::MAX);
            assert(advanced.versions().contains_key(obj));
            assert(advanced.versions()[obj] == permit_versions[obj].next_spec());
            assert(permit_view[i].version() == obj_versions@[i].1);
            assert(advanced.versions()[obj] == obj_versions@[i].1.next_spec());
            assert(next_handles[i].slot().1 == obj_versions@[i].1.next_spec());
        }
    }
    notify_successors_with_permits(&next_handles, advanced);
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
            obj_versions_write_set(task_spec.view()).contains(obj) && old(
                vdc_state,
            ).registered.contains_key(obj) ==> old(vdc_state).registered[obj].value < u64::MAX,
        old(conc_state).wf(),
        forall|obj: ObjId|
            obj_versions_write_set(task_spec.view()).contains(obj) ==> old(
                conc_state,
            ).invariants.contains_key(obj),
        forall|obj: ObjId|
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
