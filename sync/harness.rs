// Copyright (c) Mysten Labs, Inc.
// SPDX-License-Identifier: Apache-2.0
//! Harness entry points exercising the canonical Hoare-triple API and
//! transition-backed dependency protocol proofs.
use crate::get_prior_deps;
use crate::sync::schedule_contract;
use crate::sync::scheduler_notify_await;
use crate::sync::vdc_core::{ScheduleExecBody, VerifiedVdcExec};
use crate::sync::vdc_sm;
use crate::types::*;
use vstd::prelude::*;

verus! {

// ============================================================================
// Stub callback for schedule harnesses
// ============================================================================
pub struct HarnessExecBody {
    pub called: bool,
}

impl ScheduleExecBody for HarnessExecBody {
    fn run(&mut self) {
        self.called = true;
    }
}

// ============================================================================
// A. Transition sanity — raw state-machine transitions
// ============================================================================
/// Two `register_next_key` transitions on the same key: second is a no-op.
pub proof fn harness_register_next_key_transition() {
    let tracked (
        Tracked(inst),
        Tracked(mut next_writer_tok),
        Tracked(mut notify_state_tok),
        Tracked(_task_predecessors_tok),
        Tracked(_completed_tasks_tok),
    ) = vdc_sm::VdcSM::Instance::initialize(SeqNum { value: INITIAL_VERSION });

    let key = (ObjId { id: 1 }, SeqNum { value: 3 });
    inst.register_next_key(11, key, &mut next_writer_tok, &mut notify_state_tok);
    inst.register_next_key(12, key, &mut next_writer_tok, &mut notify_state_tok);
}

/// Wrapper-level transition using `token_coherent` contract.
pub proof fn harness_wrapper_register_next_key() {
    let tracked mut exec = VerifiedVdcExec::initialize_for_proof(SeqNum { value: INITIAL_VERSION });
    assert(exec.token_coherent());
    let key = (ObjId { id: 2 }, SeqNum { value: 4 });
    exec.register_next_key_step(21, key);
    assert(exec.token_coherent());
}

/// Full dependency flow: register key, register empty deps, complete.
pub proof fn harness_dependency_flow() {
    let tracked mut exec = VerifiedVdcExec::initialize_for_proof(SeqNum { value: INITIAL_VERSION });
    let key = (ObjId { id: 3 }, SeqNum { value: 5 });
    exec.register_next_key_step(31, key);

    let empty_deps = Set::<ObjKey>::empty();
    exec.register_task_deps_step(40, empty_deps);

    let next_keys = set! { key };
    exec.complete_and_signal_step(40, next_keys);

    assert(exec.token_coherent());
}

// ============================================================================
// B. Canonical API — register_objects
// ============================================================================
/// Proof harness for `register_objects` with parametric obj_versions.
pub proof fn harness_register_objects(obj_versions: Seq<(ObjId, SeqNum)>)
    requires
        obj_versions.len() >= 2,
        get_prior_deps::max_seq_num(obj_versions).value < u64::MAX,
{
    let tracked mut exec = VerifiedVdcExec::initialize_for_proof(SeqNum { value: INITIAL_VERSION });

    let (_prior_keys, next_keys) = exec.register_objects(70, obj_versions, false, false);

    assert(next_keys.len() == obj_versions.len());
    assert(exec.token_coherent());
}

/// Concrete 2-object `register_objects` with no caller preconditions.
pub proof fn harness_register_objects_concrete() {
    let obj_versions = Seq::<(ObjId, SeqNum)>::empty().push(
        (ObjId { id: 10 }, SeqNum { value: 3 }),
    ).push((ObjId { id: 11 }, SeqNum { value: 4 }));

    assert(obj_versions.len() == 2);
    assert(obj_versions[0] == (ObjId { id: 10 }, SeqNum { value: 3 }));
    assert(obj_versions[1] == (ObjId { id: 11 }, SeqNum { value: 4 }));
    assert forall|i: int| 0 <= i < obj_versions.len() implies obj_versions[i].1.value
        < u64::MAX by {
        if i == 0 {
            assert(obj_versions[i].1.value == 3);
        } else {
            assert(i == 1);
            assert(obj_versions[i].1.value == 4);
        }
    }
    get_prior_deps::lemma_max_seq_num_lt_u64_max(obj_versions);
    harness_register_objects(obj_versions);
}

/// Executable harness for `register_objects_exec`.
pub fn harness_register_objects_exec_concrete() {
    let obj_versions = Ghost(
        Seq::<(ObjId, SeqNum)>::empty().push((ObjId { id: 20 }, SeqNum { value: 6 })).push(
            (ObjId { id: 21 }, SeqNum { value: 9 }),
        ),
    );

    proof {
        assert(obj_versions@.len() == 2);
        assert(obj_versions@[0] == (ObjId { id: 20 }, SeqNum { value: 6 }));
        assert(obj_versions@[1] == (ObjId { id: 21 }, SeqNum { value: 9 }));
        assert forall|i: int| 0 <= i < obj_versions@.len() implies obj_versions@[i].1.value
            < u64::MAX by {
            if i == 0 {
                assert(obj_versions@[i].1.value == 6);
            } else {
                assert(i == 1);
                assert(obj_versions@[i].1.value == 9);
            }
        }
        get_prior_deps::lemma_max_seq_num_lt_u64_max(obj_versions@);
    }

    let mut exec = VerifiedVdcExec::initialize_for_exec(SeqNum { value: INITIAL_VERSION });
    let concrete_versions =
        vec![
        (ObjId { id: 20 }, SeqNum { value: 6 }),
        (ObjId { id: 21 }, SeqNum { value: 9 }),
    ];
    let (prior, next) = exec.register_objects_exec(71, concrete_versions, false, false);

    proof {
        assert(prior@.len() == 0 || prior@.len() > 0);  // exercised
    }
}

/// `ignore_prior = true` concrete harness.
pub proof fn harness_register_objects_ignore_prior() {
    let obj_versions = Seq::<(ObjId, SeqNum)>::empty().push(
        (ObjId { id: 30 }, SeqNum { value: 8 }),
    ).push((ObjId { id: 31 }, SeqNum { value: 11 }));

    assert(obj_versions.len() == 2);
    assert forall|i: int| 0 <= i < obj_versions.len() implies obj_versions[i].1.value
        < u64::MAX by {
        if i == 0 {
            assert(obj_versions[i].1.value == 8);
        } else {
            assert(i == 1);
            assert(obj_versions[i].1.value == 11);
        }
    }
    get_prior_deps::lemma_max_seq_num_lt_u64_max(obj_versions);

    let tracked mut exec = VerifiedVdcExec::initialize_for_proof(SeqNum { value: INITIAL_VERSION });
    let (prior_keys, next_keys) = exec.register_objects(72, obj_versions, true, false);
    assert(prior_keys.len() == 0);
    assert(next_keys.len() == obj_versions.len());
    assert(exec.token_coherent());
}

/// `ignore_next = true` concrete harness.
pub proof fn harness_register_objects_ignore_next() {
    let obj_versions = Seq::<(ObjId, SeqNum)>::empty().push(
        (ObjId { id: 40 }, SeqNum { value: 12 }),
    ).push((ObjId { id: 41 }, SeqNum { value: 13 }));

    assert(obj_versions.len() == 2);
    assert forall|i: int| 0 <= i < obj_versions.len() implies obj_versions[i].1.value
        < u64::MAX by {
        if i == 0 {
            assert(obj_versions[i].1.value == 12);
        } else {
            assert(i == 1);
            assert(obj_versions[i].1.value == 13);
        }
    }
    get_prior_deps::lemma_max_seq_num_lt_u64_max(obj_versions);

    let tracked mut exec = VerifiedVdcExec::initialize_for_proof(SeqNum { value: INITIAL_VERSION });
    let (_prior_keys, next_keys) = exec.register_objects(73, obj_versions, false, true);
    assert(next_keys.len() == 0);
    assert(exec.token_coherent());
}

// ============================================================================
// C. Canonical API — schedule (exec with body callback)
// ============================================================================
/// Full `schedule` lifecycle: register key, then schedule task with body.
pub fn harness_schedule_with_body() {
    let mut exec = VerifiedVdcExec::initialize_for_exec(SeqNum { value: INITIAL_VERSION });
    let key = (ObjId { id: 7 }, SeqNum { value: 9 });

    // Prepare: register a key so we can signal it (proof transition)
    exec.map_rt.entry_or_insert_exec(key, 1310);
    exec.notify_rt.register_exec(key);
    proof {
        exec.register_next_key_step(1310, key);
    }

    let ghost no_deps = Set::<ObjKey>::empty();
    let ghost signal_key = set! { key };
    let mut body = HarnessExecBody { called: false };
    exec.schedule(1311, Ghost(no_deps), Ghost(signal_key), &mut body);

    proof {
        assert(exec.token_coherent());
        assert(exec.task_predecessors_tok@.value().contains_key(1311));
        assert(exec.completed_tasks_tok@.value().contains(1311));
        assert(signal_key.contains(key));
        assert(exec.notify_state_tok@.value().contains_key(key)) by {
            assert(signal_key.contains(key));
        }
        assert(exec.notify_state_tok@.value()[key] == NotifyState::Signaled) by {
            assert(signal_key.contains(key));
        }
    }
}

// ============================================================================
// D. Canonical API — schedule_when_ready (proof-only)
// ============================================================================
/// Permit-contract flow exercising `schedule_when_ready`.
pub proof fn harness_schedule_when_ready() {
    let tracked mut exec = VerifiedVdcExec::initialize_for_proof(SeqNum { value: INITIAL_VERSION });

    // Set up: register key, complete a predecessor to signal it
    let key = (ObjId { id: 34 }, SeqNum { value: 9 });
    exec.register_next_key_step(1200, key);
    exec.register_task_deps_step(1201, Set::<ObjKey>::empty());
    exec.complete_and_signal_step(1201, set! { key });

    // Register deps for the task we want to schedule
    assert(!exec.task_predecessors_tok@.value().contains_key(1202));
    exec.register_task_deps_step(1202, set! { key });

    // Prove readiness via notify/await lemma
    let awaited = set! { key };
    assert(awaited == exec.task_predecessors_tok@.value()[1202]);
    assert(exec.notify_state_tok@.value().contains_key(key));
    assert(exec.notify_state_tok@.value()[key] == NotifyState::Signaled);
    scheduler_notify_await::lemma_notify_await_establishes_ready_from_maps(
        exec.notify_state_tok@.value(),
        exec.task_predecessors_tok@.value(),
        1202,
        awaited,
    );

    // Use the canonical proof-only API
    exec.schedule_when_ready(1202, Set::<ObjKey>::empty());

    assert(exec.completed_tasks_tok@.value().contains(1202));
    assert(exec.token_coherent());
}

/// Contract-level flow using permit pattern.
pub proof fn harness_permit_contract_flow() {
    let tracked mut exec = VerifiedVdcExec::initialize_for_proof(SeqNum { value: INITIAL_VERSION });

    let key = (ObjId { id: 33 }, SeqNum { value: 8 });
    exec.register_next_key_step(1100, key);

    exec.schedule_prepare_step(1101, Set::<ObjKey>::empty());
    exec.complete_and_signal_step(1101, set! { key });

    assert(!exec.task_predecessors_tok@.value().contains_key(1102));
    exec.schedule_prepare_step(1102, set! { key });
    assert(exec.ready_to_execute(1102));
    let tracked permit = exec.acquire_execution_permit(1102);
    exec.schedule_exec_step(1102, Set::<ObjKey>::empty(), permit);

    assert(exec.completed_tasks_tok@.value().contains(1102));
    assert(exec.token_coherent());
}

// ============================================================================
// E. Interleaving safety
// ============================================================================
/// Two tasks touching the same object complete in dependency order.
pub proof fn harness_two_tasks_same_object_ordering_safety() {
    let tracked mut exec = VerifiedVdcExec::initialize_for_proof(SeqNum { value: INITIAL_VERSION });

    let shared_key = (ObjId { id: 70 }, SeqNum { value: 18 });
    exec.register_next_key_step(800, shared_key);

    let empty = Set::<ObjKey>::empty();
    exec.register_task_deps_step(801, empty);
    exec.complete_and_signal_step(801, set! { shared_key });

    assert(!exec.task_predecessors_tok@.value().contains_key(802));
    assert(exec.notify_state_tok@.value().contains_key(shared_key));
    assert(exec.notify_state_tok@.value()[shared_key] == NotifyState::Signaled);
    exec.register_task_deps_step(802, set! { shared_key });
    assert(exec.task_predecessors_tok@.value().contains_key(802));
    assert(exec.task_predecessors_tok@.value()[802].contains(shared_key));
    assert(exec.notify_state_tok@.value().contains_key(shared_key));
    assert(exec.notify_state_tok@.value()[shared_key] == NotifyState::Signaled);
    exec.complete_and_signal_step(802, Set::<ObjKey>::empty());

    assert(exec.completed_tasks_tok@.value().contains(801));
    assert(exec.completed_tasks_tok@.value().contains(802));
    assert(exec.task_predecessors_tok@.value().contains_key(802));
    assert(exec.task_predecessors_tok@.value()[802].contains(shared_key));
    assert(exec.token_coherent());
}

/// Overlapping multi-object write sets preserve ordering.
pub proof fn harness_overlapping_write_set_ordering_safety() {
    let tracked mut exec = VerifiedVdcExec::initialize_for_proof(SeqNum { value: INITIAL_VERSION });

    let prior_a = (ObjId { id: 80 }, SeqNum { value: 20 });
    let prior_b = (ObjId { id: 81 }, SeqNum { value: 20 });
    let prior_c = (ObjId { id: 82 }, SeqNum { value: 20 });
    exec.register_next_key_step(900, prior_a);
    exec.register_next_key_step(900, prior_b);
    exec.register_next_key_step(900, prior_c);

    assert(exec.notify_state_tok@.value().contains_key(prior_a));
    assert(exec.notify_state_tok@.value().contains_key(prior_b));
    assert(exec.notify_state_tok@.value().contains_key(prior_c));
    exec.register_task_deps_step(901, Set::<ObjKey>::empty());
    assert(exec.task_predecessors_tok@.value().contains_key(901));
    assert(exec.notify_state_tok@.value().contains_key(prior_a));
    assert(exec.notify_state_tok@.value().contains_key(prior_b));
    assert(exec.notify_state_tok@.value().contains_key(prior_c));
    exec.complete_and_signal_step(901, set! { prior_a, prior_b, prior_c });

    assert(!exec.task_predecessors_tok@.value().contains_key(902));
    assert(exec.notify_state_tok@.value().contains_key(prior_a));
    assert(exec.notify_state_tok@.value().contains_key(prior_b));
    exec.register_task_deps_step(902, set! { prior_a, prior_b });
    assert(!exec.task_predecessors_tok@.value().contains_key(903));
    assert(exec.notify_state_tok@.value().contains_key(prior_b));
    assert(exec.notify_state_tok@.value().contains_key(prior_c));
    exec.register_task_deps_step(903, set! { prior_b, prior_c });

    assert(exec.task_predecessors_tok@.value().contains_key(902));
    assert(exec.task_predecessors_tok@.value()[902].contains(prior_a));
    assert(exec.task_predecessors_tok@.value()[902].contains(prior_b));
    assert(exec.notify_state_tok@.value()[prior_a] == NotifyState::Signaled);
    assert(exec.notify_state_tok@.value()[prior_b] == NotifyState::Signaled);
    exec.complete_and_signal_step(902, set! { prior_b, prior_c });
    assert(exec.task_predecessors_tok@.value().contains_key(903));
    assert(exec.task_predecessors_tok@.value()[903].contains(prior_b));
    assert(exec.task_predecessors_tok@.value()[903].contains(prior_c));
    assert(exec.notify_state_tok@.value().contains_key(prior_b));
    assert(exec.notify_state_tok@.value().contains_key(prior_c));
    assert(exec.notify_state_tok@.value()[prior_b] == NotifyState::Signaled);
    assert(exec.notify_state_tok@.value()[prior_c] == NotifyState::Signaled);
    exec.complete_and_signal_step(903, Set::<ObjKey>::empty());

    assert(exec.completed_tasks_tok@.value().contains(902));
    assert(exec.completed_tasks_tok@.value().contains(903));
    assert(exec.token_coherent());
}

/// Independent objects do not interfere with each other's progress.
pub proof fn harness_independent_objects_non_interference() {
    let tracked mut exec = VerifiedVdcExec::initialize_for_proof(SeqNum { value: INITIAL_VERSION });

    let left_key = (ObjId { id: 90 }, SeqNum { value: 30 });
    let right_key = (ObjId { id: 91 }, SeqNum { value: 30 });
    exec.register_next_key_step(1000, left_key);
    exec.register_next_key_step(1001, right_key);

    assert(!exec.task_predecessors_tok@.value().contains_key(1010));
    assert(exec.notify_state_tok@.value().contains_key(left_key));
    exec.register_task_deps_step(1010, set! { left_key });
    assert(!exec.task_predecessors_tok@.value().contains_key(1011));
    assert(exec.notify_state_tok@.value().contains_key(right_key));
    exec.register_task_deps_step(1011, set! { right_key });

    assert(!exec.task_predecessors_tok@.value().contains_key(1002));
    exec.register_task_deps_step(1002, Set::<ObjKey>::empty());
    assert(exec.task_predecessors_tok@.value().contains_key(1002));
    assert(exec.notify_state_tok@.value().contains_key(left_key));
    assert(exec.notify_state_tok@.value().contains_key(right_key));
    exec.complete_and_signal_step(1002, set! { left_key, right_key });
    assert(exec.task_predecessors_tok@.value().contains_key(1010));
    assert(exec.task_predecessors_tok@.value()[1010].contains(left_key));
    assert(exec.notify_state_tok@.value().contains_key(left_key));
    assert(exec.notify_state_tok@.value()[left_key] == NotifyState::Signaled);
    let right_only = set! { right_key };
    assert(right_only.contains(right_key));
    assert(exec.notify_state_tok@.value().contains_key(right_key));
    exec.complete_and_signal_step(1010, right_only);

    assert(exec.completed_tasks_tok@.value().contains(1010));
    assert(!exec.completed_tasks_tok@.value().contains(1011));

    assert(!exec.task_predecessors_tok@.value().contains_key(1003));
    exec.register_task_deps_step(1003, Set::<ObjKey>::empty());
    assert(exec.task_predecessors_tok@.value().contains_key(1003));
    assert(right_only.contains(right_key));
    assert(exec.notify_state_tok@.value().contains_key(right_key));
    exec.complete_and_signal_step(1003, right_only);
    assert(exec.task_predecessors_tok@.value().contains_key(1011));
    assert(exec.task_predecessors_tok@.value()[1011].contains(right_key));
    assert(exec.notify_state_tok@.value().contains_key(right_key));
    assert(exec.notify_state_tok@.value()[right_key] == NotifyState::Signaled);
    exec.complete_and_signal_step(1011, Set::<ObjKey>::empty());

    assert(exec.completed_tasks_tok@.value().contains(1010));
    assert(exec.completed_tasks_tok@.value().contains(1011));
    assert(exec.token_coherent());
}

} // verus!
