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
use super::signal::{
    notify_successors_untyped, receive_predecessor_permit, wait_on_prior_handles_untyped,
};
use super::state::ConcurrentRtState;
use super::vdc::{
    obj_versions_match_registered_view, obj_versions_write_set,
    registered_view_after_verified_rt_registration, task_spec_well_formed, TaskSpec, TrustedVdc,
    TrustedVdcState, VerifiedRtExecHandleBundle,
};
use crate::framework::concurrent_boundary::{
    commit_effects_concurrent, write_permit_seq_matches_invariants, write_permits_match_invariants,
};
use crate::framework::concurrent_ghost::{ObjInvariant, WritePermit, WritePermitList};
use crate::framework::store::{CommitStore, ReadOnly, ReadWrite, StoreHandle};
use crate::framework::types::*;
use vstd::map::{group_map_axioms, Map};
use vstd::prelude::*;
use vstd::seq::{group_seq_axioms, Seq};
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
    // versions of the same object receive their write permit from a predecessor
    // signal transfer in `materialize_task_write_permits_rec`.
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

proof fn lemma_task_spec_prefix_wf(obj_versions: Seq<(ObjId, SeqNum)>)
    requires
        task_spec_well_formed(obj_versions),
        obj_versions.len() > 0,
    ensures
        task_spec_well_formed(obj_versions.take(obj_versions.len() - 1)),
{
    let prefix = obj_versions.take(obj_versions.len() - 1);
    assert forall|i: int| 0 <= i < prefix.len() implies prefix[i].1.value < u64::MAX by {
        assert(prefix[i] == obj_versions[i]);
    }
    assert forall|i: int, j: int| 0 <= i < j < prefix.len() implies prefix[i].0.id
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
        initial_task_objs(prefix).contains(obj) == if last.1.value == INITIAL_VERSION {
            initial_task_objs(obj_versions).remove(last.0).contains(obj)
        } else {
            initial_task_objs(obj_versions).contains(obj)
        } by {
        if initial_task_objs(prefix).contains(obj) {
            let i = choose|i: int|
                0 <= i < prefix.len() && prefix[i].0 == obj && prefix[i].1.value == INITIAL_VERSION;
            assert(prefix[i] == obj_versions[i]);
            if last.1.value == INITIAL_VERSION && obj == last.0 {
                assert(obj_versions[i].0.id == last.0.id);
            }
        } else if !initial_task_objs(prefix).contains(obj) {
            if initial_task_objs(obj_versions).contains(obj) {
                let i = choose|i: int|
                    0 <= i < obj_versions.len() && obj_versions[i].0 == obj
                        && obj_versions[i].1.value == INITIAL_VERSION;
                if i < obj_versions.len() - 1 {
                    assert(prefix[i] == obj_versions[i]);
                }
            }
        }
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

proof fn lemma_reassemble_materialized_write_permits(
    prefix_obj_versions: Seq<(ObjId, SeqNum)>,
    invariants: Map<ObjId, ObjInvariant>,
    prefix_result: Seq<WritePermit>,
    last: (ObjId, SeqNum),
    last_permit: WritePermit,
)
    requires
        task_spec_well_formed(prefix_obj_versions.push(last)),
        forall|obj: ObjId|
            obj_versions_write_set(prefix_obj_versions.push(last)).contains(obj)
                ==> invariants.contains_key(obj) && invariants[obj].constant().0 == obj,
        forall|obj: ObjId|
            obj_versions_write_set(prefix_obj_versions).contains(obj) ==> invariants.contains_key(
                obj,
            ),
        invariants.contains_key(last.0),
        prefix_result.len() == prefix_obj_versions.len(),
        forall|i: int| 0 <= i < prefix_result.len() ==> prefix_result[i].wf(),
        forall|i: int, j: int|
            0 <= i < j < prefix_result.len() ==> prefix_result[i].obj != prefix_result[j].obj,
        write_permit_seq_matches_invariants(
            task_invariant_seq(invariants, prefix_obj_versions),
            prefix_result,
        ),
        forall|i: int|
            0 <= i < prefix_result.len() ==> prefix_result[i].version() == prefix_obj_versions[i].1,
        last_permit.wf(),
        last_permit.obj == last.0,
        last_permit.auth_id == invariants[last.0].constant().1,
        last_permit.version() == last.1,
    ensures
        prefix_result.push(last_permit).len() == prefix_obj_versions.push(last).len(),
        forall|i: int|
            0 <= i < prefix_result.push(last_permit).len() ==> prefix_result.push(
                last_permit,
            )[i].wf(),
        forall|i: int, j: int|
            0 <= i < j < prefix_result.push(last_permit).len() ==> prefix_result.push(
                last_permit,
            )[i].obj != prefix_result.push(last_permit)[j].obj,
        write_permit_seq_matches_invariants(
            task_invariant_seq(invariants, prefix_obj_versions.push(last)),
            prefix_result.push(last_permit),
        ),
        forall|i: int|
            0 <= i < prefix_result.push(last_permit).len() ==> prefix_result.push(
                last_permit,
            )[i].version() == prefix_obj_versions.push(last)[i].1,
{
    broadcast use group_seq_axioms;

    let total = prefix_obj_versions.push(last);
    let result = prefix_result.push(last_permit);

    assert(task_invariant_seq(invariants, total) =~= task_invariant_seq(
        invariants,
        prefix_obj_versions,
    ).push(invariants[last.0])) by {
        assert forall|i: int| 0 <= i < total.len() implies task_invariant_seq(invariants, total)[i]
            == task_invariant_seq(invariants, prefix_obj_versions).push(invariants[last.0])[i] by {
            if i < prefix_obj_versions.len() {
                assert(total[i] == prefix_obj_versions[i]);
            }
        }
    }

    assert forall|i: int| 0 <= i < result.len() implies result[i].wf() by {
        if i < prefix_result.len() {
            assert(result[i] == prefix_result[i]);
        }
    }
    assert forall|i: int, j: int| 0 <= i < j < result.len() implies result[i].obj
        != result[j].obj by {
        if j < prefix_result.len() {
            assert(result[i] == prefix_result[i]);
            assert(result[j] == prefix_result[j]);
        } else if i < prefix_result.len() {
            lemma_task_invariant_seq_entry_matches_obj(total, invariants, i);
            assert(result[i] == prefix_result[i]);
            assert(result[i].obj == total[i].0);
            assert(total[prefix_obj_versions.len() as int] == last);
            assert(result[i].obj.id != result[j].obj.id);
        }
    }
    assert(write_permit_seq_matches_invariants(task_invariant_seq(invariants, total), result)) by {
        assert forall|i: int| 0 <= i < result.len() implies result[i].obj == task_invariant_seq(
            invariants,
            total,
        )[i].constant().0 && result[i].auth_id == task_invariant_seq(
            invariants,
            total,
        )[i].constant().1 by {
            if i < prefix_result.len() {
                assert(result[i] == prefix_result[i]);
                assert(task_invariant_seq(invariants, total)[i] == task_invariant_seq(
                    invariants,
                    prefix_obj_versions,
                )[i]);
            }
        }
    }
    assert forall|i: int| 0 <= i < result.len() implies result[i].version() == total[i].1 by {
        if i < prefix_result.len() {
            assert(result[i] == prefix_result[i]);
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
        assert forall|obj: ObjId| prefix_permits.contains_key(obj) implies invariants.contains_key(
            obj,
        ) && invariants[obj].constant().0 == obj && invariants[obj].constant().1
            == prefix_permits[obj].auth_id && prefix_permits[obj].obj == obj
            && prefix_permits[obj].version().value == INITIAL_VERSION
            && prefix_permits[obj].wf() by {
            assert(obj != last.0);
        }
    } else {
        assert(prefix_permits == initial_permits);
        assert(prefix_permits.dom() == initial_task_objs(prefix));
        assert forall|obj: ObjId| prefix_permits.contains_key(obj) implies invariants.contains_key(
            obj,
        ) && invariants[obj].constant().0 == obj && invariants[obj].constant().1
            == prefix_permits[obj].auth_id && prefix_permits[obj].obj == obj
            && prefix_permits[obj].version().value == INITIAL_VERSION
            && prefix_permits[obj].wf() by {}
    }
}

proof fn append_materialized_write_permit(
    prefix_obj_versions: Seq<(ObjId, SeqNum)>,
    invariants: Map<ObjId, ObjInvariant>,
    tracked initial_permits: Map<ObjId, WritePermit>,
    last: (ObjId, SeqNum),
    tracked last_permit: WritePermit,
) -> (tracked result: Seq<WritePermit>)
    requires
        task_spec_well_formed(prefix_obj_versions.push(last)),
        forall|obj: ObjId|
            obj_versions_write_set(prefix_obj_versions.push(last)).contains(obj)
                ==> invariants.contains_key(obj) && invariants[obj].constant().0 == obj,
        initial_permit_map_matches_task(initial_permits, invariants, prefix_obj_versions),
        invariants.contains_key(last.0),
        last_permit.wf(),
        last_permit.obj == last.0,
        last_permit.auth_id == invariants[last.0].constant().1,
        last_permit.version() == last.1,
    ensures
        result.len() == prefix_obj_versions.push(last).len(),
        forall|i: int| 0 <= i < result.len() ==> result[i].wf(),
        forall|i: int, j: int| 0 <= i < j < result.len() ==> result[i].obj != result[j].obj,
        write_permit_seq_matches_invariants(
            task_invariant_seq(invariants, prefix_obj_versions.push(last)),
            result,
        ),
        forall|i: int|
            0 <= i < result.len() ==> result[i].version() == prefix_obj_versions.push(last)[i].1,
    decreases prefix_obj_versions.len(), 2int,
{
    broadcast use group_seq_axioms;

    let total = prefix_obj_versions.push(last);
    lemma_task_spec_prefix_wf(total);
    assert(total.take(total.len() - 1) == prefix_obj_versions) by {
        assert forall|i: int| 0 <= i < prefix_obj_versions.len() implies total.take(
            total.len() - 1,
        )[i] == prefix_obj_versions[i] by {
            assert(total[i] == prefix_obj_versions[i]);
        }
    }
    assert(task_spec_well_formed(prefix_obj_versions));
    assert forall|obj: ObjId|
        obj_versions_write_set(prefix_obj_versions).contains(obj) implies invariants.contains_key(
        obj,
    ) && invariants[obj].constant().0 == obj by {
        let i = choose|i: int|
            0 <= i < prefix_obj_versions.len() && prefix_obj_versions[i].0 == obj;
        assert(total[i] == prefix_obj_versions[i]);
        assert(obj_versions_write_set(total).contains(obj));
    }

    let tracked mut result = materialize_task_write_permits_rec(
        prefix_obj_versions,
        invariants,
        initial_permits,
    );
    let ghost prefix_result = result;
    result.tracked_push(last_permit);
    assert(result == prefix_result.push(last_permit));
    lemma_reassemble_materialized_write_permits(
        prefix_obj_versions,
        invariants,
        prefix_result,
        last,
        last_permit,
    );
    result
}

proof fn materialize_task_write_permits_rec(
    obj_versions: Seq<(ObjId, SeqNum)>,
    invariants: Map<ObjId, ObjInvariant>,
    tracked initial_permits: Map<ObjId, WritePermit>,
) -> (tracked result: Seq<WritePermit>)
    requires
        task_spec_well_formed(obj_versions),
        forall|obj: ObjId|
            obj_versions_write_set(obj_versions).contains(obj) ==> invariants.contains_key(obj)
                && invariants[obj].constant().0 == obj,
        initial_permit_map_matches_task(initial_permits, invariants, obj_versions),
    ensures
        result.len() == obj_versions.len(),
        forall|i: int| 0 <= i < result.len() ==> result[i].wf(),
        forall|i: int, j: int| 0 <= i < j < result.len() ==> result[i].obj != result[j].obj,
        write_permit_seq_matches_invariants(task_invariant_seq(invariants, obj_versions), result),
        forall|i: int| 0 <= i < result.len() ==> result[i].version() == obj_versions[i].1,
    decreases obj_versions.len(), 1int,
{
    broadcast use group_seq_axioms;

    if obj_versions.len() == 0 {
        let tracked result = Seq::<WritePermit>::tracked_empty();
        assert(write_permit_seq_matches_invariants(
            task_invariant_seq(invariants, obj_versions),
            result,
        ));
        assert forall|i: int| 0 <= i < result.len() implies result[i].version()
            == obj_versions[i].1 by {}
        result
    } else {
        let prefix = obj_versions.take(obj_versions.len() - 1);
        let last = obj_versions[obj_versions.len() - 1];
        lemma_task_spec_prefix_wf(obj_versions);
        assert forall|obj: ObjId|
            obj_versions_write_set(prefix).contains(obj) implies invariants.contains_key(obj)
            && invariants[obj].constant().0 == obj by {
            let i = choose|i: int| 0 <= i < prefix.len() && prefix[i].0 == obj;
            assert(prefix[i] == obj_versions[i]);
            assert(obj_versions_write_set(obj_versions).contains(obj));
        }
        let tracked mut initial_permits = initial_permits;
        let ghost all_initial_permits = initial_permits;

        // Obtain last_permit: from the coordinator's pool (initial) or
        // from the predecessor signal (non-initial).
        let tracked last_permit = if last.1.value == INITIAL_VERSION {
            let tracked ghost_var = initial_permits.tracked_remove(last.0);
            assert(all_initial_permits.contains_key(last.0));
            assert(ghost_var.version() == last.1);
            ghost_var
        } else {
            receive_predecessor_permit(last.0, invariants[last.0].constant().1, last.1)
        };

        lemma_initial_permit_map_matches_prefix(
            obj_versions,
            invariants,
            all_initial_permits,
            initial_permits,
        );
        append_materialized_write_permit(prefix, invariants, initial_permits, last, last_permit)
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
{
    let VerifiedRtExecHandleBundle { prior_handles, next_handles } = exec_bundle;
    wait_on_prior_handles_untyped(&prior_handles);

    if prior_handles.len() > 0 {
        vdc.remove_prior(&obj_versions);
    }
    let (value, write_data) = invoke_task_body_with_store(&*store, body);

    let tracked permit_seq = materialize_task_write_permits_rec(
        obj_versions@,
        task_invariants,
        initial_permits,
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
    }
    let _advanced = commit_effects_concurrent(
        &*store,
        task_id,
        &write_data,
        Tracked(invariant_seq),
        permits,
    );

    notify_successors_untyped(&next_handles);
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
