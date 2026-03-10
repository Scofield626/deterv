// Copyright (c) Mysten Labs, Inc.
// SPDX-License-Identifier: Apache-2.0
//! Verified sync-rt lifecycle using local wait witnesses.
//!
//! This is the proof-side counterpart to `spawn_task_sync`: registration is
//! modeled through `register_task_model_with_witnesses`, each waited
//! dependency is discharged through the bundled local `WaitWitness` map, and
//! the resulting resolved facts are folded into `all_deps_resolved` before
//! commit.
use super::committed::{
    committed_batch_from_signal_batch, lemma_committed_batch_resolves_wait_batch,
    lemma_committed_tokens_signal_to_wait,
};
use super::signal::lemma_resolved_deps_imply_all_deps_resolved;
use super::signal_protocol::{
    committed_keys_match_wait_witnesses, lemma_signal_fact_ctx_resolves_wait_batch,
    signal_fact_advance_head, signal_fact_init, signal_fact_record_committed, SignalFactCtx,
};
use super::vdc::{
    first_occurrence_map, obj_versions_match_registered, obj_versions_write_set,
    permit_matches_first_occurrence, register_task_model_with_witnesses,
    signal_batch_from_registration, signal_obligations_match_permit, wait_batch_from_registration,
    wait_witnesses_match_permit, SyncRtWaitWitnessBatch, WaitWitness,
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
pub open spec fn initial_obj_versions_resolved(
    dep_state: DepState,
    obj_versions: Seq<(ObjId, SeqNum)>,
) -> bool {
    forall|obj: ObjId|
        obj_versions_write_set(obj_versions).contains(obj) && first_occurrence_map(
            obj_versions,
        )[obj].value == INITIAL_VERSION ==> dep_state.head.contains_key(obj)
            && dep_state.head[obj].value >= INITIAL_VERSION
}

/// Sync-rt expects first-occurrence versions to be at least `INITIAL_VERSION`.
pub open spec fn obj_versions_at_or_above_initial(obj_versions: Seq<(ObjId, SeqNum)>) -> bool {
    forall|obj: ObjId|
        obj_versions_write_set(obj_versions).contains(obj) ==> first_occurrence_map(
            obj_versions,
        )[obj].value >= INITIAL_VERSION
}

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

/// Bookkeeping lemma: once a local wait witness is known resolved, that fact
/// transfers to sync-rt's first-occurrence view for the same object.
pub proof fn lemma_sync_rt_first_occurrence_resolved(
    obj_versions: Seq<(ObjId, SeqNum)>,
    wait_witnesses: Map<ObjId, WaitWitness>,
    dep_state: &DepState,
    obj: ObjId,
)
    requires
        obj_versions_write_set(obj_versions).contains(obj),
        first_occurrence_map(obj_versions).contains_key(obj),
        wait_witnesses.contains_key(obj),
        wait_witnesses[obj].obj == obj,
        wait_witnesses[obj].ver == first_occurrence_map(obj_versions)[obj],
        resolved(*dep_state, obj, wait_witnesses[obj].ver),
    ensures
        resolved(*dep_state, obj, first_occurrence_map(obj_versions)[obj]),
{
}

/// Derive `all_deps_resolved` for a sync-rt permit using the bundled local
/// wait-witness map, assuming those waited dependencies are already known
/// resolved.
pub proof fn lemma_sync_rt_resolved_wait_witnesses_resolve_permit(
    obj_versions: Seq<(ObjId, SeqNum)>,
    tracked permit: &Permit,
    wait_witnesses: Map<ObjId, WaitWitness>,
    dep_state: &DepState,
)
    requires
        permit_matches_first_occurrence(*permit, obj_versions),
        wait_witnesses_match_permit(wait_witnesses, *permit),
        initial_obj_versions_resolved(*dep_state, obj_versions),
        obj_versions_at_or_above_initial(obj_versions),
        forall|obj: ObjId|
            wait_witnesses.contains_key(obj) ==> resolved(*dep_state, obj, wait_witnesses[obj].ver),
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
            assert(wait_witnesses.contains_key(obj));
            assert(wait_witnesses[obj].obj == obj);
            assert(wait_witnesses[obj].ver == permit.deps[obj]);
            assert(resolved(*dep_state, obj, wait_witnesses[obj].ver));
            lemma_sync_rt_first_occurrence_resolved(obj_versions, wait_witnesses, dep_state, obj);
        }
    }

    lemma_resolved_deps_imply_all_deps_resolved(permit, dep_state);
}

/// Derive `all_deps_resolved` for a sync-rt permit directly from
/// `all_obj_versions_resolved`, with no trusted bridge.
pub proof fn lemma_sync_rt_waits_resolve_permit(
    obj_versions: Seq<(ObjId, SeqNum)>,
    tracked permit: &Permit,
    wait_witnesses: Map<ObjId, WaitWitness>,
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

/// Verified P9b variant: derive `all_deps_resolved` for a sync-rt permit using
/// persistent committed-fact tokens tracked by `SignalFactSM`, with no trusted
/// wait bridge.
pub proof fn lemma_sync_rt_signal_fact_ctx_resolve_permit(
    obj_versions: Seq<(ObjId, SeqNum)>,
    tracked permit: &Permit,
    tracked ctx: &SignalFactCtx,
    tracked wait_batch: &SyncRtWaitWitnessBatch,
    dep_state: &DepState,
)
    requires
        permit_matches_first_occurrence(*permit, obj_versions),
        wait_witnesses_match_permit(wait_batch.wait_witnesses, *permit),
        initial_obj_versions_resolved(*dep_state, obj_versions),
        obj_versions_at_or_above_initial(obj_versions),
        committed_keys_match_wait_witnesses(ctx.committed_keys, wait_batch.wait_witnesses),
        super::signal_protocol::signal_fact_ctx_tracks(*ctx, *dep_state),
    ensures
        all_deps_resolved(*dep_state, *permit),
{
    lemma_signal_fact_ctx_resolves_wait_batch(ctx, wait_batch, dep_state);
    lemma_sync_rt_resolved_wait_witnesses_resolve_permit(
        obj_versions,
        permit,
        wait_batch.wait_witnesses,
        dep_state,
    );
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

    lemma_sync_rt_waits_resolve_permit(obj_versions, &permit, wait_witnesses, dep_state);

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

/// Lifecycle proof for sync-rt using the local wait-witness API.
pub proof fn lifecycle_with_sync_rt_controller(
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
    simulate_sync_rt_worker(task_id, obj_versions, ctrl, dep_state)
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

    let tracked (proof1, ctrl1) = lifecycle_with_sync_rt_controller(
        t1,
        obj_versions1,
        ctrl0,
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

    let tracked (proof2, _ctrl2) = lifecycle_with_sync_rt_controller(
        t2,
        obj_versions2,
        ctrl1,
        &mut dep_state,
    );
    assert(proof2.task_id == t2);
}

/// Two-task sync-rt chain, but with the predecessor's `CommitProof`
/// reinterpreted as committed-version tokens for the successor wait.
pub proof fn harness_sync_rt_two_task_chain_via_committed_tokens() {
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

    let ghost state_before_t1 = dep_state;
    let tracked reg1 = register_task_model_with_witnesses(t1, obj_versions1, ctrl0, &dep_state);
    let tracked _wait_batch1 = wait_batch_from_registration(&reg1);
    let tracked signal_batch1 = signal_batch_from_registration(&reg1);
    assert(signal_obligations_match_permit(
        signal_batch1.signal_obligations,
        reg1.registration.permit,
    ));
    assert(signal_batch1.signal_obligations.dom() =~= Set::empty().insert(obj)) by {
        assert forall|o: ObjId|
            signal_batch1.signal_obligations.dom().contains(o) == Set::empty().insert(obj).contains(
                o,
            ) by {
            if signal_batch1.signal_obligations.dom().contains(o) {
                assert(reg1.registration.permit.writes.contains(o));
                assert(obj_versions_write_set(obj_versions1).contains(o));
                assert(o == obj);
            } else if Set::empty().insert(obj).contains(o) {
                assert(o == obj);
                assert(obj_versions_write_set(obj_versions1).contains(o)) by {
                    assert(0 <= 0 < obj_versions1.len());
                    assert(obj_versions1[0].0 == o);
                }
                assert(reg1.registration.permit.writes.contains(o));
                assert(signal_batch1.signal_obligations.dom().contains(o));
            }
        }
    }
    assert(permit_matches_first_occurrence(reg1.registration.permit, obj_versions1));
    lemma_sync_rt_waits_resolve_permit(
        obj_versions1,
        &reg1.registration.permit,
        reg1.wait_witnesses,
        &dep_state,
    );
    let tracked super::vdc::SyncRtRegistrationWitness {
        registration: reg1_registration,
        wait_witnesses: _wait_witnesses1,
        signal_obligations: _signal_obligations1,
    } = reg1;
    let tracked super::vdc::SyncRtRegistration { permit: permit1, controller: ctrl1 } =
        reg1_registration;
    let ghost writes1 = permit1.writes;
    let tracked proof1 = commit_and_prove(&mut dep_state, permit1);
    assert forall|o: ObjId|
        signal_batch1.signal_obligations.dom().contains(o) implies proof1.new_versions.contains_key(
        o,
    ) && proof1.new_versions[o] == signal_batch1.signal_obligations[o].next_ver by {
        assert(o == obj);
        assert(proof1.new_versions.contains_key(o));
        assert(proof1.new_versions[o] == head_version(state_before_t1.head, o).next_spec());
        assert(signal_batch1.signal_obligations[o].next_ver == v1);
    }
    let tracked committed_batch1 = committed_batch_from_signal_batch(&signal_batch1, &proof1);

    assert(writes1.contains(obj)) by {
        assert(obj_versions_write_set(obj_versions1).contains(obj)) by {
            assert(0 <= 0 < obj_versions1.len());
            assert(obj_versions1[0].0 == obj);
        }
        assert(writes1 == obj_versions_write_set(obj_versions1));
    }
    assert(dep_state.head.contains_key(obj));
    assert(dep_state.head[obj] == v1);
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

    let tracked reg2 = register_task_model_with_witnesses(t2, obj_versions2, ctrl1, &dep_state);
    let tracked wait_batch2 = wait_batch_from_registration(&reg2);
    assert(wait_witnesses_match_permit(wait_batch2.wait_witnesses, reg2.registration.permit));
    assert(wait_batch2.wait_witnesses.dom() =~= Set::empty().insert(obj)) by {
        assert forall|o: ObjId|
            wait_batch2.wait_witnesses.dom().contains(o) == Set::empty().insert(obj).contains(
                o,
            ) by {
            if wait_batch2.wait_witnesses.dom().contains(o) {
                assert(reg2.registration.permit.deps.contains_key(o));
                assert(obj_versions_write_set(obj_versions2).contains(o));
                assert(o == obj);
            } else if Set::empty().insert(obj).contains(o) {
                assert(o == obj);
                assert(obj_versions_write_set(obj_versions2).contains(o)) by {
                    assert(0 <= 0 < obj_versions2.len());
                    assert(obj_versions2[0].0 == o);
                }
                assert(reg2.registration.permit.deps.contains_key(o));
                assert(reg2.registration.permit.deps[o].value > INITIAL_VERSION);
                assert(wait_batch2.wait_witnesses.dom().contains(o));
            }
        }
    }

    assert(signal_batch1.signal_obligations.dom() =~= wait_batch2.wait_witnesses.dom()) by {
        assert(signal_batch1.signal_obligations.dom() =~= Set::empty().insert(obj));
        assert(wait_batch2.wait_witnesses.dom() =~= Set::empty().insert(obj));
    }
    assert forall|o: ObjId|
        wait_batch2.wait_witnesses.dom().contains(
            o,
        ) implies signal_batch1.signal_obligations[o].next_ver
        == wait_batch2.wait_witnesses[o].ver by {
        assert(o == obj);
        assert(signal_batch1.signal_obligations[o].next_ver == v1);
        assert(obj_versions_write_set(obj_versions2).contains(o)) by {
            assert(0 <= 0 < obj_versions2.len());
            assert(obj_versions2[0].0 == o);
        }
        assert(first_occurrence_map(obj_versions2).contains_key(o));
        assert(reg2.registration.permit.deps.contains_key(o));
        assert(reg2.registration.permit.deps[o] == first_occurrence_map(obj_versions2)[o]);
        assert(first_occurrence_map(obj_versions2)[o] == v1);
        assert(wait_batch2.wait_witnesses[o].ver == reg2.registration.permit.deps[o]);
    }
    lemma_committed_tokens_signal_to_wait(
        committed_batch1.committed_tokens,
        signal_batch1.signal_obligations,
        wait_batch2.wait_witnesses,
    );
    lemma_committed_batch_resolves_wait_batch(&committed_batch1, &wait_batch2, &dep_state);
    assert(permit_matches_first_occurrence(reg2.registration.permit, obj_versions2));
    lemma_sync_rt_resolved_wait_witnesses_resolve_permit(
        obj_versions2,
        &reg2.registration.permit,
        wait_batch2.wait_witnesses,
        &dep_state,
    );
    assert(resolved(dep_state, obj, v1));
}

/// Two-task chain using the `SignalFactSM` persistent committed-fact protocol
/// instead of the older linear committed-batch bridge.
pub proof fn harness_sync_rt_two_task_chain_via_signal_fact_sm() {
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

    let ghost state_before_t1 = dep_state;
    let tracked reg1 = register_task_model_with_witnesses(t1, obj_versions1, ctrl0, &dep_state);
    let tracked signal_batch1 = signal_batch_from_registration(&reg1);
    assert(signal_obligations_match_permit(
        signal_batch1.signal_obligations,
        reg1.registration.permit,
    ));
    assert(permit_matches_first_occurrence(reg1.registration.permit, obj_versions1));
    lemma_sync_rt_waits_resolve_permit(
        obj_versions1,
        &reg1.registration.permit,
        reg1.wait_witnesses,
        &dep_state,
    );
    let tracked super::vdc::SyncRtRegistrationWitness {
        registration: reg1_registration,
        wait_witnesses: _wait_witnesses1,
        signal_obligations: _signal_obligations1,
    } = reg1;
    let tracked super::vdc::SyncRtRegistration { permit: permit1, controller: ctrl1 } =
        reg1_registration;
    let ghost writes1 = permit1.writes;
    let tracked proof1 = commit_and_prove(&mut dep_state, permit1);
    signal_fact_advance_head(&mut fact_ctx, writes1, state_before_t1, &dep_state);

    assert(signal_batch1.signal_obligations.dom().contains(obj));
    assert(proof1.new_versions.contains_key(obj));
    assert(proof1.new_versions[obj] == signal_batch1.signal_obligations[obj].next_ver) by {
        assert(signal_batch1.signal_obligations[obj].next_ver == v1);
        assert(proof1.new_versions[obj] == head_version(state_before_t1.head, obj).next_spec());
    }
    let tracked _token1 = signal_fact_record_committed(
        &mut fact_ctx,
        obj,
        proof1.new_versions[obj],
    );

    assert(writes1.contains(obj)) by {
        assert(obj_versions_write_set(obj_versions1).contains(obj)) by {
            assert(0 <= 0 < obj_versions1.len());
            assert(obj_versions1[0].0 == obj);
        }
        assert(writes1 == obj_versions_write_set(obj_versions1));
    }
    assert(dep_state.head.contains_key(obj));
    assert(dep_state.head[obj] == v1);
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

    let tracked reg2 = register_task_model_with_witnesses(t2, obj_versions2, ctrl1, &dep_state);
    let tracked wait_batch2 = wait_batch_from_registration(&reg2);
    assert(wait_witnesses_match_permit(wait_batch2.wait_witnesses, reg2.registration.permit));
    assert(permit_matches_first_occurrence(reg2.registration.permit, obj_versions2));
    assert(obj_versions_write_set(obj_versions2).contains(obj)) by {
        assert(0 <= 0 < obj_versions2.len());
        assert(obj_versions2[0].0 == obj);
    }
    assert(reg2.registration.permit.deps.contains_key(obj));
    assert(reg2.registration.permit.deps[obj] == v1);
    assert(reg2.registration.permit.deps[obj].value > INITIAL_VERSION);
    assert(wait_batch2.wait_witnesses.contains_key(obj));
    assert(wait_batch2.wait_witnesses[obj].obj == obj);
    assert(wait_batch2.wait_witnesses[obj].ver == v1);

    assert(committed_keys_match_wait_witnesses(fact_ctx.committed_keys, wait_batch2.wait_witnesses))
        by {
        assert(fact_ctx.committed_keys.contains((obj, v1)));
        assert(wait_batch2.wait_witnesses.dom() =~= Set::empty().insert(obj));
        assert(wait_batch2.wait_witnesses[obj].ver == v1);
    }
    lemma_sync_rt_signal_fact_ctx_resolve_permit(
        obj_versions2,
        &reg2.registration.permit,
        &fact_ctx,
        &wait_batch2,
        &dep_state,
    );
    assert(resolved(dep_state, obj, v1));
}

} // verus!
