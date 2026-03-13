// Copyright (c) Mysten Labs, Inc.
// SPDX-License-Identifier: Apache-2.0
#![deny(unsafe_code)]
//! Verified runtime lifecycle using local wait witnesses.
//!
//! This is the proof-side counterpart to `spawn_task_verified`: registration is
//! modeled through `register_task_model`, initial-version
//! dependencies are discharged directly from `dep_state.head`, and waited
//! dependencies are discharged from the predecessor committed facts tracked in
//! `SignalFactCtx`.
use super::signal::lemma_resolved_deps_imply_all_deps_resolved;
use super::signal_facts::{
    committed_keys_cover_permit_deps, lemma_signal_fact_ctx_resolves_non_initial_permit_deps,
    signal_fact_advance_head, signal_fact_ctx_tracks, signal_fact_init,
    signal_fact_record_committed, SignalFactCtx,
};
use super::vdc::{
    first_occurrence_map, lemma_registered_versions_below_max, obj_versions_match_registered,
    obj_versions_write_set, permit_matches_first_occurrence, register_task_model,
};
use crate::framework::boundary::{advance_head, head_version};
use crate::framework::ghost_state::*;
use crate::framework::types::*;
use crate::sync::pessimistic::dep_controller::{
    controller_inv, init_controller, lemma_commit_preserves_controller_inv, registered_version,
    DepController,
};
use crate::sync::pessimistic::protocol::{commit_and_prove, commit_proof_valid, CommitProof};
use vstd::map::Map;
use vstd::prelude::*;
use vstd::set::Set;

verus! {

/// Initial-version entries in `obj_versions` that do not produce a runtime
/// wait handle must already be present in the ghost head state.
pub(crate) open spec fn initial_obj_versions_resolved(
    dep_state: DepState,
    obj_versions: Seq<(ObjId, SeqNum)>,
) -> bool {
    forall|obj: ObjId|
        obj_versions_write_set(obj_versions).contains(obj) && first_occurrence_map(
            obj_versions,
        )[obj].value == INITIAL_VERSION ==> dep_state.head.contains_key(obj)
            && dep_state.head[obj].value >= INITIAL_VERSION
}

/// Verified-rt expects first-occurrence versions to be at least `INITIAL_VERSION`.
pub(crate) open spec fn obj_versions_at_or_above_initial(
    obj_versions: Seq<(ObjId, SeqNum)>,
) -> bool {
    forall|obj: ObjId|
        obj_versions_write_set(obj_versions).contains(obj) ==> first_occurrence_map(
            obj_versions,
        )[obj].value >= INITIAL_VERSION
}

/// Every non-initial first-occurrence dependency is present in the signal-fact
/// context's committed summary.
pub(crate) open spec fn signal_fact_ctx_covers_non_initial_obj_versions(
    committed_keys: Set<(ObjId, SeqNum)>,
    obj_versions: Seq<(ObjId, SeqNum)>,
) -> bool {
    forall|obj: ObjId|
        obj_versions_write_set(obj_versions).contains(obj) && first_occurrence_map(
            obj_versions,
        )[obj].value > INITIAL_VERSION ==> committed_keys.contains(
            (obj, first_occurrence_map(obj_versions)[obj]),
        )
}

proof fn lemma_single_obj_versions_preconditions(
    ctrl: DepController,
    dep_state: DepState,
    committed_keys: Set<(ObjId, SeqNum)>,
    obj: ObjId,
    ver: SeqNum,
)
    requires
        registered_version(ctrl, obj) == ver,
        ver.value >= INITIAL_VERSION,
        ver.value == INITIAL_VERSION ==> dep_state.head.contains_key(obj)
            && dep_state.head[obj].value >= INITIAL_VERSION,
        ver.value > INITIAL_VERSION ==> committed_keys.contains((obj, ver)),
    ensures
        obj_versions_match_registered(ctrl, Seq::empty().push((obj, ver))),
        initial_obj_versions_resolved(dep_state, Seq::empty().push((obj, ver))),
        obj_versions_at_or_above_initial(Seq::empty().push((obj, ver))),
        signal_fact_ctx_covers_non_initial_obj_versions(
            committed_keys,
            Seq::empty().push((obj, ver)),
        ),
{
    let obj_versions = Seq::empty().push((obj, ver));
    assert(obj_versions_write_set(obj_versions).contains(obj)) by {
        assert(0 <= 0 < obj_versions.len());
        assert(obj_versions[0].0 == obj);
    }
    assert(first_occurrence_map(obj_versions).contains_key(obj));
    assert(first_occurrence_map(obj_versions)[obj] == ver);
    assert forall|o: ObjId| obj_versions_write_set(obj_versions).contains(o) implies o == obj by {
        let i = choose|i: int| 0 <= i < obj_versions.len() && obj_versions[i].0 == o;
        assert(obj_versions.len() == 1);
        assert(0 <= i < obj_versions.len());
        assert(i == 0);
        assert(obj_versions[0].0 == obj);
    }

    assert(obj_versions_match_registered(ctrl, obj_versions)) by {
        assert forall|o: ObjId|
            obj_versions_write_set(obj_versions).contains(o) implies first_occurrence_map(
            obj_versions,
        )[o] == registered_version(ctrl, o) by {
            assert(o == obj);
            assert(first_occurrence_map(obj_versions)[o] == ver);
            assert(registered_version(ctrl, o) == ver);
        }
    }

    assert(initial_obj_versions_resolved(dep_state, obj_versions)) by {
        assert forall|o: ObjId|
            obj_versions_write_set(obj_versions).contains(o) && first_occurrence_map(
                obj_versions,
            )[o].value == INITIAL_VERSION implies dep_state.head.contains_key(o)
            && dep_state.head[o].value >= INITIAL_VERSION by {
            assert(o == obj);
            assert(first_occurrence_map(obj_versions)[o] == ver);
            assert(ver.value == INITIAL_VERSION);
            assert(dep_state.head.contains_key(o));
            assert(dep_state.head[o].value >= INITIAL_VERSION);
        }
    }

    assert(obj_versions_at_or_above_initial(obj_versions)) by {
        assert forall|o: ObjId|
            obj_versions_write_set(obj_versions).contains(o) implies first_occurrence_map(
            obj_versions,
        )[o].value >= INITIAL_VERSION by {
            assert(o == obj);
            assert(first_occurrence_map(obj_versions)[o] == ver);
        }
    }

    assert(signal_fact_ctx_covers_non_initial_obj_versions(committed_keys, obj_versions)) by {
        assert forall|o: ObjId|
            obj_versions_write_set(obj_versions).contains(o) && first_occurrence_map(
                obj_versions,
            )[o].value > INITIAL_VERSION implies committed_keys.contains(
            (o, first_occurrence_map(obj_versions)[o]),
        ) by {
            assert(o == obj);
            assert(first_occurrence_map(obj_versions)[o] == ver);
            assert(committed_keys.contains((o, ver)));
        }
    }
}

/// Derive `all_deps_resolved` for a verified-runtime permit using the bundled local
/// wait-witness map, assuming those waited dependencies are already known
/// resolved.
proof fn lemma_verified_rt_resolved_non_initial_deps_resolve_permit(
    obj_versions: Seq<(ObjId, SeqNum)>,
    tracked permit: &Permit,
    dep_state: &DepState,
)
    requires
        permit_matches_first_occurrence(*permit, obj_versions),
        initial_obj_versions_resolved(*dep_state, obj_versions),
        obj_versions_at_or_above_initial(obj_versions),
        forall|obj: ObjId|
            permit.deps.contains_key(obj) && permit.deps[obj].value > INITIAL_VERSION ==> resolved(
                *dep_state,
                obj,
                permit.deps[obj],
            ),
    ensures
        all_deps_resolved(*dep_state, *permit),
{
    assert forall|obj: ObjId| permit.deps.contains_key(obj) implies resolved(
        *dep_state,
        obj,
        permit.deps[obj],
    ) by {
        assert(obj_versions_write_set(obj_versions).contains(obj));
        assert(first_occurrence_map(obj_versions).contains_key(obj));
        assert(permit.deps[obj] == first_occurrence_map(obj_versions)[obj]);
        if permit.deps[obj].value == INITIAL_VERSION {
            assert(dep_state.head.contains_key(obj));
            assert(dep_state.head[obj].value >= INITIAL_VERSION);
            assert(permit.deps[obj].value <= dep_state.head[obj].value);
        } else {
            assert(permit.deps[obj].value > INITIAL_VERSION);
            assert(resolved(*dep_state, obj, permit.deps[obj]));
            assert(resolved(*dep_state, obj, first_occurrence_map(obj_versions)[obj]));
        }
    }

    lemma_resolved_deps_imply_all_deps_resolved(permit, dep_state);
}

/// Derive `all_deps_resolved` for a verified-runtime permit using the persistent
/// committed-fact summary tracked by `SignalFactCtx`.
proof fn lemma_verified_rt_signal_fact_ctx_resolve_permit(
    obj_versions: Seq<(ObjId, SeqNum)>,
    tracked permit: &Permit,
    tracked ctx: &SignalFactCtx,
    dep_state: &DepState,
)
    requires
        permit_matches_first_occurrence(*permit, obj_versions),
        initial_obj_versions_resolved(*dep_state, obj_versions),
        obj_versions_at_or_above_initial(obj_versions),
        committed_keys_cover_permit_deps(ctx.committed_keys, *permit),
        signal_fact_ctx_tracks(*ctx, *dep_state),
    ensures
        all_deps_resolved(*dep_state, *permit),
{
    lemma_signal_fact_ctx_resolves_non_initial_permit_deps(ctx, permit, dep_state);
    lemma_verified_rt_resolved_non_initial_deps_resolve_permit(obj_versions, permit, dep_state);
}

/// Simulation lemma for the verified-runtime worker shape:
/// register -> wait -> commit -> signal.
pub(crate) proof fn simulate_verified_rt_worker(
    task_id: TaskId,
    obj_versions: Seq<(ObjId, SeqNum)>,
    tracked ctrl: DepController,
    tracked fact_ctx: &SignalFactCtx,
    tracked dep_state: &mut DepState,
) -> (tracked result: (CommitProof, DepController))
    requires
        !old(dep_state).completed_tasks.contains(task_id),
        controller_inv(ctrl, *old(dep_state)),
        forall|obj: ObjId|
            obj_versions_write_set(obj_versions).contains(obj) && ctrl.registered.contains_key(obj)
                ==> ctrl.registered[obj].value < u64::MAX,
        forall|obj: ObjId|
            obj_versions_write_set(obj_versions).contains(obj) && old(dep_state).head.contains_key(
                obj,
            ) ==> old(dep_state).head[obj].value < u64::MAX,
        forall|obj: ObjId|
            obj_versions_write_set(obj_versions).contains(obj) ==> registered_version(
                ctrl,
                obj,
            ).value >= head_version(old(dep_state).head, obj).value,
        obj_versions_match_registered(ctrl, obj_versions),
        initial_obj_versions_resolved(*old(dep_state), obj_versions),
        obj_versions_at_or_above_initial(obj_versions),
        signal_fact_ctx_tracks(*fact_ctx, *old(dep_state)),
        signal_fact_ctx_covers_non_initial_obj_versions(fact_ctx.committed_keys, obj_versions),
    ensures
        dep_state.head == advance_head(old(dep_state).head, obj_versions_write_set(obj_versions)),
        dep_state.completed_tasks == old(dep_state).completed_tasks.insert(task_id),
        forall|obj: ObjId|
            obj_versions_write_set(obj_versions).contains(obj) ==> dep_state.head.contains_key(obj)
                && dep_state.head[obj] == head_version(old(dep_state).head, obj).next_spec(),
        forall|obj: ObjId|
            !obj_versions_write_set(obj_versions).contains(obj) && old(dep_state).head.contains_key(
                obj,
            ) ==> dep_state.head.contains_key(obj) && dep_state.head[obj] == old(
                dep_state,
            ).head[obj],
        result.0.task_id == task_id,
        result.0.writes == obj_versions_write_set(obj_versions),
        commit_proof_valid(result.0, *dep_state),
        forall|obj: ObjId|
            obj_versions_write_set(obj_versions).contains(obj) ==> result.1.registered.contains_key(
                obj,
            ) && result.1.registered[obj].value == registered_version(ctrl, obj).value + 1,
        controller_inv(result.1, *dep_state),
{
    let ghost old_state = *dep_state;
    let tracked reg = register_task_model(task_id, obj_versions, ctrl, dep_state);
    let tracked super::vdc::VerifiedRtRegistrationWitness { permit, controller: new_ctrl } = reg;
    let ghost writes = obj_versions_write_set(obj_versions);

    assert(permit_matches_first_occurrence(permit, obj_versions));
    assert(committed_keys_cover_permit_deps(fact_ctx.committed_keys, permit)) by {
        assert forall|obj: ObjId|
            permit.deps.contains_key(obj) && permit.deps[obj].value
                > INITIAL_VERSION implies fact_ctx.committed_keys.contains(
            (obj, permit.deps[obj]),
        ) by {
            assert(obj_versions_write_set(obj_versions).contains(obj));
            assert(first_occurrence_map(obj_versions).contains_key(obj));
            assert(permit.deps[obj] == first_occurrence_map(obj_versions)[obj]);
            assert(fact_ctx.committed_keys.contains(
                (obj, first_occurrence_map(obj_versions)[obj]),
            ));
        }
    }

    lemma_verified_rt_signal_fact_ctx_resolve_permit(obj_versions, &permit, fact_ctx, dep_state);

    let tracked proof = commit_and_prove(dep_state, permit);
    assert(dep_state.head == advance_head(old_state.head, writes));
    lemma_commit_preserves_controller_inv(new_ctrl, old_state, *dep_state, writes);
    (proof, new_ctrl)
}

// =========================================================================
// Harness
// =========================================================================
/// Two-task verified-runtime chain on one object.
proof fn harness_verified_rt_two_task_chain() {
    let obj = ObjId { id: 1 };
    let t1: TaskId = 1;
    let t2: TaskId = 2;
    let v0 = SeqNum { value: INITIAL_VERSION };
    let v1 = v0.next_spec();

    let tracked mut dep_state = DepState {
        head: Map::empty().insert(obj, v0),
        completed_tasks: Set::empty(),
    };
    let tracked mut fact_ctx = signal_fact_init(&dep_state);

    let tracked ctrl0 = init_controller(&dep_state);
    let obj_versions1 = Seq::empty().push((obj, v0));
    assert(registered_version(ctrl0, obj) == v0);
    lemma_single_obj_versions_preconditions(ctrl0, dep_state, fact_ctx.committed_keys, obj, v0);

    let ghost state_before_t1 = dep_state;
    let tracked (proof1, ctrl1) = simulate_verified_rt_worker(
        t1,
        obj_versions1,
        ctrl0,
        &fact_ctx,
        &mut dep_state,
    );
    assert(proof1.task_id == t1);
    assert(dep_state.head.contains_key(obj)) by {
        assert(obj_versions_write_set(obj_versions1).contains(obj)) by {
            assert(0 <= 0 < obj_versions1.len());
            assert(obj_versions1[0].0 == obj);
        }
    }
    assert(dep_state.head[obj] == v1) by {
        assert(obj_versions_write_set(obj_versions1).contains(obj)) by {
            assert(0 <= 0 < obj_versions1.len());
            assert(obj_versions1[0].0 == obj);
        }
        assert(dep_state.head.contains_key(obj));
    }
    signal_fact_advance_head(
        &mut fact_ctx,
        obj_versions_write_set(obj_versions1),
        state_before_t1,
        &dep_state,
    );
    let tracked _token1 = signal_fact_record_committed(&mut fact_ctx, obj, v1);
    assert(ctrl1.registered.contains_key(obj));
    assert(ctrl1.registered[obj] == v1);

    let obj_versions2 = Seq::empty().push((obj, v1));
    assert(registered_version(ctrl1, obj) == v1);
    assert(fact_ctx.committed_keys.contains((obj, v1)));
    lemma_single_obj_versions_preconditions(ctrl1, dep_state, fact_ctx.committed_keys, obj, v1);

    let tracked (proof2, _ctrl2) = simulate_verified_rt_worker(
        t2,
        obj_versions2,
        ctrl1,
        &fact_ctx,
        &mut dep_state,
    );
    assert(proof2.task_id == t2);
}

} // verus!
