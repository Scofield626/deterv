// Copyright (c) Mysten Labs, Inc.
// SPDX-License-Identifier: Apache-2.0
#![deny(unsafe_code)]
//! Task lifecycle using a thread pool with synchronous primitives.
//!
//! `spawn_task_verified` and `spawn_task_verified_detached` replace
//! `unverified_rt::spawn_task` with pool-based implementations using
//! synchronous primitives that live entirely in the Verus world.
use std::sync::Arc;
use std::vec::Vec;

use super::pool::{PoolHandle, TrustedPool};
use super::signal::{
    notify_successors_untyped, receive_predecessor_frag, wait_on_prior_handles_untyped,
};
use super::state::{ConcurrentRtState, VerifiedRtState};
use super::vdc::{
    first_occurrence_map, obj_versions_match_registered_view, obj_versions_write_set,
    registered_view_after_verified_rt_registration, task_spec_well_formed, TaskSpec, TrustedVdc,
    TrustedVdcState, VerifiedRtExecHandleBundle,
};
use crate::framework::boundary::advance_head;
use crate::framework::concurrent_boundary::{
    commit_effects_concurrent, write_frag_seq_matches_invariants, write_frags_match_invariants,
};
use crate::framework::concurrent_ghost::{ObjInvariant, WriteFrag, WriteFragList};
use crate::framework::types::*;
use vstd::map::{group_map_axioms, Map};
use vstd::prelude::*;
use vstd::seq::{group_seq_axioms, Seq};
use vstd::set::Set;

verus! {

#[verifier::external_body]
fn invoke_task_body<F: FnOnce() -> T + Send + 'static, T: Send + 'static>(body: F) -> (value: T) {
    body()
}

#[verifier::external_body]
fn invoke_task_body_detached<F: FnOnce() + Send + 'static>(body: F) {
    body()
}

pub(crate) struct ConcurrentTaskRegistration {
    exec_bundle: VerifiedRtExecHandleBundle,
    task_invariants: Ghost<Map<ObjId, ObjInvariant>>,
    initial_frags: Tracked<Map<ObjId, WriteFrag>>,
}

pub open spec fn initial_task_objs(obj_versions: Seq<(ObjId, SeqNum)>) -> Set<ObjId> {
    // Only first writers consume the coordinator's initial fragment pool. Later
    // versions of the same object receive their fragment from a predecessor
    // signal transfer in `materialize_task_write_frags_rec`.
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

pub open spec fn initial_frag_map_matches_task(
    initial_frags: Map<ObjId, WriteFrag>,
    invariants: Map<ObjId, ObjInvariant>,
    obj_versions: Seq<(ObjId, SeqNum)>,
) -> bool {
    &&& initial_frags.dom() == initial_task_objs(obj_versions)
    &&& forall|obj: ObjId|
        initial_frags.contains_key(obj) ==> invariants.contains_key(obj)
            && invariants[obj].constant().0 == obj && invariants[obj].constant().1
            == initial_frags[obj].auth_id && initial_frags[obj].obj == obj
            && initial_frags[obj].version().value == INITIAL_VERSION && initial_frags[obj].wf()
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
            assert(initial_task_objs(obj_versions).contains(obj));
            if last.1.value == INITIAL_VERSION && obj == last.0 {
                assert(obj_versions[i].0.id == last.0.id);
                assert(i < obj_versions.len() - 1);
                assert(false);
            }
        } else if last.1.value == INITIAL_VERSION {
            if initial_task_objs(obj_versions).remove(last.0).contains(obj) {
                assert(initial_task_objs(obj_versions).contains(obj));
                let i = choose|i: int|
                    0 <= i < obj_versions.len() && obj_versions[i].0 == obj
                        && obj_versions[i].1.value == INITIAL_VERSION;
                if i == obj_versions.len() - 1 {
                    assert(obj == last.0);
                    assert(!initial_task_objs(obj_versions).remove(last.0).contains(obj));
                    assert(false);
                } else {
                    assert(prefix[i] == obj_versions[i]);
                    assert(initial_task_objs(prefix).contains(obj));
                }
            }
        } else if initial_task_objs(obj_versions).contains(obj) {
            let i = choose|i: int|
                0 <= i < obj_versions.len() && obj_versions[i].0 == obj && obj_versions[i].1.value
                    == INITIAL_VERSION;
            if i == obj_versions.len() - 1 {
                assert(obj == last.0);
                assert(last.1.value == INITIAL_VERSION);
                assert(false);
            } else {
                assert(prefix[i] == obj_versions[i]);
                assert(initial_task_objs(prefix).contains(obj));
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

proof fn lemma_reassemble_materialized_write_frags(
    prefix_obj_versions: Seq<(ObjId, SeqNum)>,
    invariants: Map<ObjId, ObjInvariant>,
    prefix_result: Seq<WriteFrag>,
    last: (ObjId, SeqNum),
    last_frag: WriteFrag,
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
        write_frag_seq_matches_invariants(
            task_invariant_seq(invariants, prefix_obj_versions),
            prefix_result,
        ),
        forall|i: int|
            0 <= i < prefix_result.len() ==> prefix_result[i].version() == prefix_obj_versions[i].1,
        last_frag.wf(),
        last_frag.obj == last.0,
        last_frag.auth_id == invariants[last.0].constant().1,
        last_frag.version() == last.1,
    ensures
        prefix_result.push(last_frag).len() == prefix_obj_versions.push(last).len(),
        forall|i: int|
            0 <= i < prefix_result.push(last_frag).len() ==> prefix_result.push(last_frag)[i].wf(),
        forall|i: int, j: int|
            0 <= i < j < prefix_result.push(last_frag).len() ==> prefix_result.push(
                last_frag,
            )[i].obj != prefix_result.push(last_frag)[j].obj,
        write_frag_seq_matches_invariants(
            task_invariant_seq(invariants, prefix_obj_versions.push(last)),
            prefix_result.push(last_frag),
        ),
        forall|i: int|
            0 <= i < prefix_result.push(last_frag).len() ==> prefix_result.push(
                last_frag,
            )[i].version() == prefix_obj_versions.push(last)[i].1,
{
    broadcast use group_seq_axioms;

    let total = prefix_obj_versions.push(last);
    let result = prefix_result.push(last_frag);

    assert(result.len() == total.len());
    assert(task_invariant_seq(invariants, total) == task_invariant_seq(
        invariants,
        prefix_obj_versions,
    ).push(invariants[last.0])) by {
        assert forall|i: int| 0 <= i < total.len() implies task_invariant_seq(invariants, total)[i]
            == task_invariant_seq(invariants, prefix_obj_versions).push(invariants[last.0])[i] by {
            if i < prefix_obj_versions.len() {
                assert(total[i] == prefix_obj_versions[i]);
                assert(task_invariant_seq(invariants, total)[i] == invariants[total[i].0]);
                assert(task_invariant_seq(invariants, prefix_obj_versions)[i]
                    == invariants[prefix_obj_versions[i].0]);
            } else {
                assert(i == prefix_obj_versions.len());
                assert(total[i] == last);
            }
        }
    }

    assert forall|i: int| 0 <= i < result.len() implies result[i].wf() by {
        if i < prefix_result.len() {
            assert(result[i] == prefix_result[i]);
        } else {
            assert(i == prefix_result.len());
            assert(result[i] == last_frag);
        }
    }
    assert forall|i: int, j: int| 0 <= i < j < result.len() implies result[i].obj
        != result[j].obj by {
        if j < prefix_result.len() {
            assert(result[i] == prefix_result[i]);
            assert(result[j] == prefix_result[j]);
        } else {
            assert(j == prefix_result.len());
            assert(result[j] == last_frag);
            if i < prefix_result.len() {
                lemma_task_invariant_seq_entry_matches_obj(total, invariants, i);
                assert(result[i] == prefix_result[i]);
                assert(result[i].obj == task_invariant_seq(
                    invariants,
                    prefix_obj_versions,
                )[i].constant().0);
                assert(task_invariant_seq(invariants, total)[i] == task_invariant_seq(
                    invariants,
                    prefix_obj_versions,
                )[i]);
                assert(total[i] == prefix_obj_versions[i]);
                assert(result[i].obj == total[i].0);
                assert(total[prefix_obj_versions.len() as int] == last);
                assert(result[j].obj == total[prefix_obj_versions.len() as int].0);
                assert(result[i].obj.id != result[j].obj.id);
            }
        }
    }
    assert(write_frag_seq_matches_invariants(task_invariant_seq(invariants, total), result)) by {
        assert forall|i: int| 0 <= i < result.len() implies result[i].obj == task_invariant_seq(
            invariants,
            total,
        )[i].constant().0 && result[i].auth_id == task_invariant_seq(
            invariants,
            total,
        )[i].constant().1 by {
            if i < prefix_result.len() {
                assert(result[i] == prefix_result[i]);
                assert(prefix_result[i].obj == task_invariant_seq(
                    invariants,
                    prefix_obj_versions,
                )[i].constant().0);
                assert(prefix_result[i].auth_id == task_invariant_seq(
                    invariants,
                    prefix_obj_versions,
                )[i].constant().1);
                assert(task_invariant_seq(invariants, total)[i] == task_invariant_seq(
                    invariants,
                    prefix_obj_versions,
                )[i]);
            } else {
                assert(i == prefix_result.len());
                assert(result[i] == last_frag);
                assert(task_invariant_seq(invariants, total)[i] == invariants[last.0]);
            }
        }
    }
    assert forall|i: int| 0 <= i < result.len() implies result[i].version() == total[i].1 by {
        if i < prefix_result.len() {
            assert(result[i] == prefix_result[i]);
            assert(prefix_result[i].version() == prefix_obj_versions[i].1);
            assert(total[i] == prefix_obj_versions[i]);
        } else {
            assert(i == prefix_result.len());
            assert(result[i] == last_frag);
            assert(total[i] == last);
        }
    }
}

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

proof fn materialize_task_write_frags_rec(
    obj_versions: Seq<(ObjId, SeqNum)>,
    invariants: Map<ObjId, ObjInvariant>,
    tracked initial_frags: Map<ObjId, WriteFrag>,
) -> (tracked result: Seq<WriteFrag>)
    requires
        task_spec_well_formed(obj_versions),
        forall|obj: ObjId|
            obj_versions_write_set(obj_versions).contains(obj) ==> invariants.contains_key(obj)
                && invariants[obj].constant().0 == obj,
        initial_frag_map_matches_task(initial_frags, invariants, obj_versions),
    ensures
        result.len() == obj_versions.len(),
        forall|i: int| 0 <= i < result.len() ==> result[i].wf(),
        forall|i: int, j: int| 0 <= i < j < result.len() ==> result[i].obj != result[j].obj,
        write_frag_seq_matches_invariants(task_invariant_seq(invariants, obj_versions), result),
        forall|i: int| 0 <= i < result.len() ==> result[i].version() == obj_versions[i].1,
    decreases obj_versions.len(),
{
    broadcast use group_seq_axioms;

    if obj_versions.len() == 0 {
        let tracked result = Seq::<WriteFrag>::tracked_empty();
        assert(write_frag_seq_matches_invariants(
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
        lemma_initial_task_objs_prefix(obj_versions);
        assert forall|obj: ObjId|
            obj_versions_write_set(prefix).contains(obj) implies invariants.contains_key(obj)
            && invariants[obj].constant().0 == obj by {
            let i = choose|i: int| 0 <= i < prefix.len() && prefix[i].0 == obj;
            assert(prefix[i] == obj_versions[i]);
            assert(obj_versions_write_set(obj_versions).contains(obj));
        }
        let tracked mut initial_frags = initial_frags;
        if last.1.value == INITIAL_VERSION {
            let ghost all_initial_frags = initial_frags;
            let tracked last_frag = initial_frags.tracked_remove(last.0);
            assert(initial_task_objs(obj_versions).contains(last.0));
            assert(all_initial_frags.contains_key(last.0));
            assert(last_frag == all_initial_frags[last.0]);
            assert(all_initial_frags[last.0].version().value == INITIAL_VERSION);
            assert(last_frag.version().value == INITIAL_VERSION);
            assert(all_initial_frags[last.0].obj == last.0);
            assert(last_frag.version() == last.1);
            assert(last_frag.obj == last.0);
            assert(last_frag.auth_id == invariants[last.0].constant().1);
            assert(initial_frag_map_matches_task(initial_frags, invariants, prefix)) by {
                assert(initial_frags.dom() == initial_task_objs(prefix));
                assert forall|obj: ObjId|
                    initial_frags.contains_key(obj) implies invariants.contains_key(obj)
                    && invariants[obj].constant().0 == obj && invariants[obj].constant().1
                    == initial_frags[obj].auth_id && initial_frags[obj].obj == obj
                    && initial_frags[obj].version().value == INITIAL_VERSION
                    && initial_frags[obj].wf() by {
                    assert(obj != last.0);
                }
            }
            let tracked mut result = materialize_task_write_frags_rec(
                prefix,
                invariants,
                initial_frags,
            );
            let ghost prefix_result = result;
            result.tracked_push(last_frag);
            assert(result == prefix_result.push(last_frag));
            lemma_reassemble_materialized_write_frags(
                prefix,
                invariants,
                prefix_result,
                last,
                last_frag,
            );
            result
        } else {
            assert(initial_frag_map_matches_task(initial_frags, invariants, prefix)) by {
                assert(initial_frags.dom() == initial_task_objs(prefix));
                assert forall|obj: ObjId|
                    initial_frags.contains_key(obj) implies invariants.contains_key(obj)
                    && invariants[obj].constant().0 == obj && invariants[obj].constant().1
                    == initial_frags[obj].auth_id && initial_frags[obj].obj == obj
                    && initial_frags[obj].version().value == INITIAL_VERSION
                    && initial_frags[obj].wf() by {}
            }
            let tracked mut result = materialize_task_write_frags_rec(
                prefix,
                invariants,
                initial_frags,
            );
            let tracked last_frag = receive_predecessor_frag(
                last.0,
                invariants[last.0].constant().1,
                last.1,
            );
            let ghost prefix_result = result;
            result.tracked_push(last_frag);
            assert(result == prefix_result.push(last_frag));
            lemma_reassemble_materialized_write_frags(
                prefix,
                invariants,
                prefix_result,
                last,
                last_frag,
            );
            result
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
            ).frag_pool.contains_key(obj),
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
        conc_state.frag_pool == old(conc_state).frag_pool.remove_keys(
            initial_task_objs(task_spec.view()),
        ),
        result.task_invariants@ == old(conc_state).invariants,
        result.initial_frags@ == old(conc_state).frag_pool.restrict(
            initial_task_objs(task_spec.view()),
        ),
        initial_frag_map_matches_task(
            result.initial_frags@,
            result.task_invariants@,
            task_spec.view(),
        ),
{
    let ghost old_conc_state = *conc_state;
    let ghost initial_objs = initial_task_objs(task_spec.view());
    let exec_bundle = vdc.register_task_bundle_with_state(task_id, task_spec, Tracked(vdc_state));
    let tracked initial_frags = conc_state.frag_pool.tracked_remove_keys(initial_objs);
    let result = ConcurrentTaskRegistration {
        exec_bundle,
        task_invariants: Ghost(old_conc_state.invariants),
        initial_frags: Tracked(initial_frags),
    };
    proof {
        broadcast use group_map_axioms;

        assert(conc_state.wf()) by {
            assert forall|obj: ObjId|
                conc_state.invariants.contains_key(
                    obj,
                ) implies conc_state.invariants[obj].constant().0 == obj by {
                assert(conc_state.invariants == old_conc_state.invariants);
                assert(old_conc_state.wf());
            }
            assert forall|obj: ObjId|
                conc_state.frag_pool.contains_key(obj) implies conc_state.invariants.contains_key(
                obj,
            ) && conc_state.invariants[obj].constant().0 == obj
                && conc_state.invariants[obj].constant().1 == conc_state.frag_pool[obj].auth_id
                && conc_state.frag_pool[obj].obj == obj && conc_state.frag_pool[obj].version().value
                == INITIAL_VERSION && conc_state.frag_pool[obj].wf() by {
                assert(old_conc_state.frag_pool.contains_key(obj));
                assert(!initial_objs.contains(obj));
            }
        }
        assert(initial_frag_map_matches_task(
            result.initial_frags@,
            result.task_invariants@,
            task_spec.view(),
        )) by {
            assert(result.initial_frags@ == old_conc_state.frag_pool.restrict(initial_objs));
            assert(result.initial_frags@.dom() == initial_task_objs(task_spec.view())) by {
                assert forall|obj: ObjId|
                    result.initial_frags@.contains_key(obj) == initial_task_objs(
                        task_spec.view(),
                    ).contains(obj) by {
                    if result.initial_frags@.contains_key(obj) {
                        assert(old_conc_state.frag_pool.contains_key(obj));
                        assert(initial_objs.contains(obj));
                    } else if initial_task_objs(task_spec.view()).contains(obj) {
                        assert(initial_objs.contains(obj));
                        assert(old_conc_state.frag_pool.contains_key(obj));
                        assert(result.initial_frags@.contains_key(obj));
                    }
                }
            }
            assert forall|obj: ObjId|
                result.initial_frags@.contains_key(
                    obj,
                ) implies result.task_invariants@.contains_key(obj)
                && result.task_invariants@[obj].constant().0 == obj
                && result.task_invariants@[obj].constant().1 == result.initial_frags@[obj].auth_id
                && result.initial_frags@[obj].obj == obj
                && result.initial_frags@[obj].version().value == INITIAL_VERSION
                && result.initial_frags@[obj].wf() by {
                assert(old_conc_state.frag_pool.contains_key(obj));
            }
        }
    }
    result
}

/// Worker function executed on the thread pool with concurrent ghost commit.
fn run_registered_task_concurrent<F: FnOnce() -> T + Send + 'static, T: Send + 'static>(
    vdc: Arc<TrustedVdc>,
    obj_versions: Vec<(ObjId, SeqNum)>,
    exec_bundle: VerifiedRtExecHandleBundle,
    Ghost(task_invariants): Ghost<Map<ObjId, ObjInvariant>>,
    Tracked(initial_frags): Tracked<Map<ObjId, WriteFrag>>,
    body: F,
) -> (value: T)
    requires
        vdc.well_formed(),
        task_spec_well_formed(obj_versions@),
        forall|obj: ObjId|
            obj_versions_write_set(obj_versions@).contains(obj) ==> task_invariants.contains_key(
                obj,
            ) && task_invariants[obj].constant().0 == obj,
        initial_frag_map_matches_task(initial_frags, task_invariants, obj_versions@),
{
    let VerifiedRtExecHandleBundle { prior_handles, next_handles } = exec_bundle;
    wait_on_prior_handles_untyped(&prior_handles);

    if prior_handles.len() > 0 {
        vdc.remove_prior(&obj_versions);
    }
    let value = invoke_task_body(body);

    proof {
        assert forall|obj: ObjId|
            obj_versions_write_set(obj_versions@).contains(
                obj,
            ) implies task_invariants.contains_key(obj) && task_invariants[obj].constant().0
            == obj by {
            if obj_versions_write_set(obj_versions@).contains(obj) {
                assert(task_invariants.contains_key(obj));
                assert(task_invariants[obj].constant().0 == obj);
            }
        }
        assert(initial_frag_map_matches_task(initial_frags, task_invariants, obj_versions@));
    }
    let tracked frag_seq = materialize_task_write_frags_rec(
        obj_versions@,
        task_invariants,
        initial_frags,
    );
    let tracked invariant_seq = materialize_task_invariant_seq(obj_versions@, task_invariants);
    let frags = WriteFragList { len: obj_versions.len(), frags: Tracked(frag_seq) };
    proof {
        assert(frags.wf());
        assert(frags.no_overflow()) by {
            assert forall|i: int|
                0 <= i < frags.view().len() implies frags.view()[i].version().value < u64::MAX by {
                assert(frags.view()[i].version() == obj_versions@[i].1);
                assert(obj_versions@[i].1.value < u64::MAX);
            }
        }
        assert(invariant_seq == task_invariant_seq(task_invariants, obj_versions@));
        assert(write_frags_match_invariants(invariant_seq, frags));
    }
    let _advanced = commit_effects_concurrent(Tracked(invariant_seq), frags);

    notify_successors_untyped(&next_handles);
    value
}

/// Worker function executed on the thread pool.
fn run_registered_task<F: FnOnce() -> T + Send + 'static, T: Send + 'static>(
    vdc: Arc<TrustedVdc>,
    obj_versions: Vec<(ObjId, SeqNum)>,
    exec_bundle: VerifiedRtExecHandleBundle,
    body: F,
) -> (value: T)
    requires
        vdc.well_formed(),
{
    let VerifiedRtExecHandleBundle { prior_handles, next_handles } = exec_bundle;
    wait_on_prior_handles_untyped(&prior_handles);

    // Fast path: if all objects are at INITIAL_VERSION, no prior slots were
    // inserted into the VDC map, so remove_prior would be n no-op DashMap
    // lookups.  Skip the call entirely when prior_handles is empty.
    if prior_handles.len() > 0 {
        vdc.remove_prior(&obj_versions);
    }
    let value = invoke_task_body(body);

    notify_successors_untyped(&next_handles);
    value
}

fn register_task_with_rt_state(
    vdc: &TrustedVdc,
    task_spec: &TaskSpec,
    task_id: TaskId,
    Tracked(rt_state): Tracked<&mut VerifiedRtState>,
) -> (result: VerifiedRtExecHandleBundle)
    requires
        old(rt_state).inv(vdc),
        old(rt_state).allocated_task_ids.contains(task_id),
        !old(rt_state).completed_tasks.contains(task_id),
        task_spec.well_formed(),
        obj_versions_match_registered_view(old(rt_state).registered, task_spec.view()),
        forall|obj: ObjId|
            obj_versions_write_set(task_spec.view()).contains(obj) && old(
                rt_state,
            ).registered.contains_key(obj) ==> old(rt_state).registered[obj].value < u64::MAX,
        forall|obj: ObjId|
            obj_versions_write_set(task_spec.view()).contains(obj) ==> old(
                rt_state,
            ).head.contains_key(obj) && old(rt_state).head[obj].value >= first_occurrence_map(
                task_spec.view(),
            )[obj].value,
    ensures
        rt_state.inv(vdc),
        rt_state.allocated_task_ids == old(rt_state).allocated_task_ids,
        registered_view_after_verified_rt_registration(
            old(rt_state).registered,
            rt_state.registered,
            task_spec.view(),
        ),
        rt_state.head == advance_head(old(rt_state).head, obj_versions_write_set(task_spec.view())),
        rt_state.completed_tasks == old(rt_state).completed_tasks.insert(task_id),
{
    let ghost old_state = *rt_state;
    let ghost obj_versions = task_spec.view();
    let obj_versions_exec = task_spec.as_vec();
    proof {
        assert(old_state.ghost_inv());
        assert(vdc.registered_view() == old_state.registered);
        assert(vdc.allocated_task_ids() == old_state.allocated_task_ids);
    }
    let (prior_handles, next_handles) = vdc.register_handles_primitive(
        task_id,
        obj_versions_exec,
        Ghost(old_state.registered),
        Ghost(old_state.allocated_task_ids),
    );
    let exec_bundle = VerifiedRtExecHandleBundle { prior_handles, next_handles };

    proof {
        assert(vdc.well_formed());
        assert(registered_view_after_verified_rt_registration(
            old_state.registered,
            vdc.registered_view(),
            obj_versions,
        ));
        rt_state.advance_for_spawn(vdc, task_id, obj_versions);
    }

    exec_bundle
}

/// Spawn a task onto the verified thread pool.
///
/// The coordinator calls this sequentially for each task.
///
/// Returns the pool handle for callers that need to join on the task result.
pub fn spawn_task_verified<F: FnOnce() -> T + Send + 'static, T: Send + 'static>(
    pool: &TrustedPool,
    vdc: Arc<TrustedVdc>,
    task_spec: TaskSpec,
    task_id: TaskId,
    Tracked(rt_state): Tracked<&mut VerifiedRtState>,
    body: F,
) -> (result: PoolHandle<T>)
    requires
        old(rt_state).inv(&vdc),
        old(rt_state).allocated_task_ids.contains(task_id),
        !old(rt_state).completed_tasks.contains(task_id),
        task_spec.well_formed(),
        obj_versions_match_registered_view(old(rt_state).registered, task_spec.view()),
        forall|obj: ObjId|
            obj_versions_write_set(task_spec.view()).contains(obj) && old(
                rt_state,
            ).registered.contains_key(obj) ==> old(rt_state).registered[obj].value < u64::MAX,
        forall|obj: ObjId|
            obj_versions_write_set(task_spec.view()).contains(obj) ==> old(
                rt_state,
            ).head.contains_key(obj) && old(rt_state).head[obj].value >= first_occurrence_map(
                task_spec.view(),
            )[obj].value,
    ensures
        rt_state.inv(&vdc),
        rt_state.allocated_task_ids == old(rt_state).allocated_task_ids,
        registered_view_after_verified_rt_registration(
            old(rt_state).registered,
            rt_state.registered,
            task_spec.view(),
        ),
        rt_state.head == advance_head(old(rt_state).head, obj_versions_write_set(task_spec.view())),
        rt_state.completed_tasks == old(rt_state).completed_tasks.insert(task_id),
{
    let exec_bundle = register_task_with_rt_state(&vdc, &task_spec, task_id, Tracked(rt_state));
    let obj_versions = task_spec.into_vec();
    proof {
        assert(vdc.well_formed());
    }
    let handle = pool.submit(move || run_registered_task(vdc, obj_versions, exec_bundle, body));
    handle
}

/// Spawn a task onto the verified thread pool with worker-side concurrent commit.
pub fn spawn_task_verified_concurrent<F: FnOnce() -> T + Send + 'static, T: Send + 'static>(
    pool: &TrustedPool,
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
            ).frag_pool.contains_key(obj),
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
        conc_state.frag_pool == old(conc_state).frag_pool.remove_keys(
            initial_task_objs(task_spec.view()),
        ),
{
    let ConcurrentTaskRegistration {
        exec_bundle,
        task_invariants: Ghost(task_invariants),
        initial_frags: Tracked(initial_frags),
    } = register_task_concurrent(
        &vdc,
        &task_spec,
        task_id,
        Tracked(vdc_state),
        Tracked(conc_state),
    );
    let obj_versions = task_spec.into_vec();
    let handle = pool.submit(
        move ||
            run_registered_task_concurrent(
                vdc,
                obj_versions,
                exec_bundle,
                Ghost(task_invariants),
                Tracked(initial_frags),
                body,
            ),
    );
    handle
}

/// Spawn a fire-and-forget task onto the verified thread pool.
///
/// This is the lower-overhead path for batch scheduling when the caller does
/// not need a per-task join handle or result channel.
pub fn spawn_task_verified_detached<F: FnOnce() + Send + 'static>(
    pool: &TrustedPool,
    vdc: Arc<TrustedVdc>,
    task_spec: TaskSpec,
    task_id: TaskId,
    Tracked(rt_state): Tracked<&mut VerifiedRtState>,
    body: F,
)
    requires
        old(rt_state).inv(&vdc),
        old(rt_state).allocated_task_ids.contains(task_id),
        !old(rt_state).completed_tasks.contains(task_id),
        task_spec.well_formed(),
        obj_versions_match_registered_view(old(rt_state).registered, task_spec.view()),
        forall|obj: ObjId|
            obj_versions_write_set(task_spec.view()).contains(obj) && old(
                rt_state,
            ).registered.contains_key(obj) ==> old(rt_state).registered[obj].value < u64::MAX,
        forall|obj: ObjId|
            obj_versions_write_set(task_spec.view()).contains(obj) ==> old(
                rt_state,
            ).head.contains_key(obj) && old(rt_state).head[obj].value >= first_occurrence_map(
                task_spec.view(),
            )[obj].value,
    ensures
        rt_state.inv(&vdc),
        rt_state.allocated_task_ids == old(rt_state).allocated_task_ids,
        registered_view_after_verified_rt_registration(
            old(rt_state).registered,
            rt_state.registered,
            task_spec.view(),
        ),
        rt_state.head == advance_head(old(rt_state).head, obj_versions_write_set(task_spec.view())),
        rt_state.completed_tasks == old(rt_state).completed_tasks.insert(task_id),
{
    let exec_bundle = register_task_with_rt_state(&vdc, &task_spec, task_id, Tracked(rt_state));
    let obj_versions = task_spec.into_vec();
    proof {
        assert(vdc.well_formed());
    }
    pool.submit_detached(
        move ||
            {
                run_registered_task(
                    vdc,
                    obj_versions,
                    exec_bundle,
                    move || invoke_task_body_detached(body),
                )
            },
    );
}

} // verus!
