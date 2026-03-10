// Copyright (c) Mysten Labs, Inc.
// SPDX-License-Identifier: Apache-2.0
//! Verified sync-rt lifecycle using local wait witnesses.
//!
//! This is the proof-side counterpart to `spawn_task_sync`: registration is
//! modeled through `register_task_model_with_witnesses`, each waited
//! dependency is discharged through the bundled local `WaitWitness` map, and
//! the resulting resolved facts are folded into `all_deps_resolved` before
//! commit.
use super::signal::lemma_resolved_deps_imply_all_deps_resolved;
use super::vdc::{
    first_occurrence_map, obj_versions_match_registered, obj_versions_write_set,
    permit_matches_first_occurrence, register_task_model_with_witnesses,
    signal_batch_from_registration, signal_obligations_match_permit,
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

/// Every first-occurrence dependency version is already resolved in `dep_state`.
/// This is the runtime invariant: by the time a task starts, all predecessor
/// commits are reflected in `dep_state.head`.  Strictly stronger than
/// `initial_obj_versions_resolved` + `obj_versions_at_or_above_initial`.
pub open spec fn all_obj_versions_resolved(
    dep_state: DepState,
    obj_versions: Seq<(ObjId, SeqNum)>,
) -> bool {
    forall|obj: ObjId|
        obj_versions_write_set(obj_versions).contains(obj) ==> resolved(
            dep_state,
            obj,
            first_occurrence_map(obj_versions)[obj],
        )
}

/// Derive `all_deps_resolved` for a sync-rt permit directly from
/// `all_obj_versions_resolved`, with no trusted bridge.
pub proof fn lemma_sync_rt_waits_resolve_permit(
    obj_versions: Seq<(ObjId, SeqNum)>,
    tracked permit: &Permit,
    dep_state: &DepState,
)
    requires
        permit_matches_first_occurrence(*permit, obj_versions),
        all_obj_versions_resolved(*dep_state, obj_versions),
    ensures
        all_deps_resolved(*dep_state, *permit),
{
    assert forall|obj: ObjId| permit.deps.contains_key(obj) implies resolved(
        *dep_state,
        obj,
        permit.deps[obj],
    ) by {
        assert(obj_versions_write_set(obj_versions).contains(obj));
        assert(permit.deps[obj] == first_occurrence_map(obj_versions)[obj]);
        assert(resolved(*dep_state, obj, first_occurrence_map(obj_versions)[obj]));
    }
    lemma_resolved_deps_imply_all_deps_resolved(permit, dep_state);
}

/// After the sync-rt wait phase, the eventual commit proof matches the exact
/// successor slot version for each written object.
pub proof fn lemma_commit_proof_matches_signal_obligations(
    signal_obligations: Map<ObjId, super::vdc::SignalObligation>,
    ctrl: DepController,
    old_state: DepState,
    permit_deps: Map<ObjId, SeqNum>,
    permit_writes: Set<ObjId>,
    tracked proof: &CommitProof,
)
    requires
        signal_obligations.dom() =~= permit_writes,
        forall|obj: ObjId|
            signal_obligations.dom().contains(obj) ==> permit_deps.contains_key(obj)
                && signal_obligations[obj].obj == obj && signal_obligations[obj].next_ver
                == permit_deps[obj].next_spec(),
        forall|obj: ObjId|
            permit_deps.contains_key(obj) ==> resolved(old_state, obj, permit_deps[obj]),
        proof.writes == permit_writes,
        forall|obj: ObjId|
            permit_writes.contains(obj) ==> head_version(old_state.head, obj).value < u64::MAX,
        forall|obj: ObjId|
            permit_writes.contains(obj) ==> proof.new_versions.contains_key(obj)
                && proof.new_versions[obj] == head_version(old_state.head, obj).next_spec(),
        forall|obj: ObjId|
            permit_writes.contains(obj) && ctrl.registered.contains_key(obj)
                ==> ctrl.registered[obj].value < u64::MAX,
        forall|obj: ObjId|
            permit_writes.contains(obj) ==> registered_version(ctrl, obj).value >= head_version(
                old_state.head,
                obj,
            ).value,
        forall|obj: ObjId|
            permit_writes.contains(obj) ==> permit_deps[obj] == registered_version(ctrl, obj),
    ensures
        forall|obj: ObjId|
            signal_obligations.dom().contains(obj) ==> proof.new_versions[obj]
                == signal_obligations[obj].next_ver,
{
    assert forall|obj: ObjId| signal_obligations.dom().contains(obj) implies proof.new_versions[obj]
        == signal_obligations[obj].next_ver by {
        assert(permit_writes.contains(obj));
        assert(permit_deps.contains_key(obj));
        assert(old_state.head.contains_key(obj));
        assert(permit_deps[obj].value <= old_state.head[obj].value);
        assert(permit_deps[obj] == registered_version(ctrl, obj));

        if ctrl.registered.contains_key(obj) {
            assert(registered_version(ctrl, obj) == ctrl.registered[obj]);
            assert(ctrl.registered[obj].value < u64::MAX);
        } else {
            assert(registered_version(ctrl, obj).value == INITIAL_VERSION);
        }

        assert(head_version(old_state.head, obj) == old_state.head[obj]);
        assert(old_state.head[obj].value <= permit_deps[obj].value);
        assert(old_state.head[obj] == permit_deps[obj]);

        assert(proof.new_versions.contains_key(obj));
        assert(proof.new_versions[obj] == head_version(old_state.head, obj).next_spec());
        assert(signal_obligations[obj].next_ver == permit_deps[obj].next_spec());
        assert(proof.new_versions[obj] == signal_obligations[obj].next_ver);
    }
}

/// Simulation lemma for the sync-rt worker shape:
/// register -> wait -> commit -> signal.
pub proof fn simulate_sync_rt_worker(
    task_id: TaskId,
    obj_versions: Seq<(ObjId, SeqNum)>,
    tracked ctrl: DepController,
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
        all_obj_versions_resolved(*old(dep_state), obj_versions),
    ensures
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
    let tracked reg = register_task_model_with_witnesses(task_id, obj_versions, ctrl, dep_state);
    let tracked signal_batch = signal_batch_from_registration(&reg);
    let tracked super::vdc::SyncRtRegistrationWitness {
        registration,
        wait_witnesses,
        signal_obligations,
    } = reg;
    let tracked super::vdc::SyncRtRegistration { permit, controller: new_ctrl } = registration;
    let ghost writes = obj_versions_write_set(obj_versions);
    let ghost permit_deps = permit.deps;
    let ghost permit_writes = permit.writes;

    assert(permit_matches_first_occurrence(permit, obj_versions));
    assert(signal_batch.signal_obligations == signal_obligations);
    assert(signal_batch.writes == permit.writes);
    assert(signal_obligations_match_permit(signal_batch.signal_obligations, permit));

    lemma_sync_rt_waits_resolve_permit(obj_versions, &permit, dep_state);

    let tracked proof = commit_and_prove(dep_state, permit);
    lemma_commit_proof_matches_signal_obligations(
        signal_batch.signal_obligations,
        ctrl,
        old_state,
        permit_deps,
        permit_writes,
        &proof,
    );
    assert(dep_state.head == advance_head(old_state.head, writes));
    lemma_commit_preserves_controller_inv(new_ctrl, old_state, *dep_state, writes);
    (proof, new_ctrl)
}

// =========================================================================
// Harness
// =========================================================================
/// Two-task sync-rt chain on one object.
pub proof fn harness_sync_rt_two_task_chain() {
    let obj = ObjId { id: 1 };
    let t1: TaskId = 1;
    let t2: TaskId = 2;
    let v0 = SeqNum { value: INITIAL_VERSION };
    let v1 = v0.next_spec();

    let tracked mut dep_state = DepState {
        head: Map::empty().insert(obj, v0),
        completed_tasks: Set::empty(),
    };

    let tracked ctrl0 = init_controller(&dep_state);
    let obj_versions1 = Seq::empty().push((obj, v0));

    assert(obj_versions_match_registered(ctrl0, obj_versions1)) by {
        assert(obj_versions_write_set(obj_versions1).contains(obj)) by {
            assert(0 <= 0 < obj_versions1.len());
            assert(obj_versions1[0].0 == obj);
        }
        assert(first_occurrence_map(obj_versions1).contains_key(obj));
        assert(first_occurrence_map(obj_versions1)[obj] == v0);
        assert(registered_version(ctrl0, obj) == v0);
    }
    assert(all_obj_versions_resolved(dep_state, obj_versions1)) by {
        assert(obj_versions_write_set(obj_versions1).contains(obj)) by {
            assert(0 <= 0 < obj_versions1.len());
            assert(obj_versions1[0].0 == obj);
        }
        assert(first_occurrence_map(obj_versions1).contains_key(obj));
        assert(first_occurrence_map(obj_versions1)[obj] == v0);
        assert(dep_state.head.contains_key(obj));
        assert(dep_state.head[obj].value >= v0.value);
    }

    let tracked (proof1, ctrl1) = simulate_sync_rt_worker(t1, obj_versions1, ctrl0, &mut dep_state);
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
    assert(ctrl1.registered.contains_key(obj));
    assert(ctrl1.registered[obj] == v1);

    let obj_versions2 = Seq::empty().push((obj, v1));
    assert(obj_versions_match_registered(ctrl1, obj_versions2)) by {
        assert(obj_versions_write_set(obj_versions2).contains(obj)) by {
            assert(0 <= 0 < obj_versions2.len());
            assert(obj_versions2[0].0 == obj);
        }
        assert(first_occurrence_map(obj_versions2).contains_key(obj));
        assert(first_occurrence_map(obj_versions2)[obj] == v1);
        assert(registered_version(ctrl1, obj) == v1);
    }
    assert(all_obj_versions_resolved(dep_state, obj_versions2)) by {
        assert(obj_versions_write_set(obj_versions2).contains(obj)) by {
            assert(0 <= 0 < obj_versions2.len());
            assert(obj_versions2[0].0 == obj);
        }
        assert(first_occurrence_map(obj_versions2).contains_key(obj));
        assert(first_occurrence_map(obj_versions2)[obj] == v1);
        assert(dep_state.head.contains_key(obj));
        assert(dep_state.head[obj].value >= v1.value);
    }

    let tracked (proof2, _ctrl2) = simulate_sync_rt_worker(
        t2,
        obj_versions2,
        ctrl1,
        &mut dep_state,
    );
    assert(proof2.task_id == t2);
}

} // verus!
