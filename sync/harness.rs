// Copyright (c) Mysten Labs, Inc.
// SPDX-License-Identifier: Apache-2.0
//! Harness entry points for transition-backed dependency protocol proofs.
use crate::get_prior_deps;
use crate::sync::scheduler_notify_await;
use crate::sync::vdc_exec::{ScheduleExecBody, VerifiedVdcExec};
use crate::sync::vdc_sm;
use crate::types::*;
use vstd::prelude::*;

verus! {

/// Initial placeholder harness used to keep the module wired while we add
/// transition-level concurrent scenarios.
pub proof fn harness_sync_scaffold() {
}

/// Stub business logic callback object for schedule-exec-with-body harnesses.
pub struct HarnessExecBody {
    pub called: bool,
}

impl ScheduleExecBody for HarnessExecBody {
    fn run(&mut self) {
        self.called = true;
    }
}

/// First concrete transition harness: initialize and perform two
/// `register_next_key` transitions on the same key.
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

/// Wrapper-level harness for the same transition, using the
/// `VerifiedVdcExec` coherence contract.
pub proof fn harness_wrapper_register_next_key_transition() {
    let tracked mut exec = VerifiedVdcExec::initialize_for_proof(SeqNum { value: INITIAL_VERSION });
    assert(exec.token_coherent());
    let key = (ObjId { id: 2 }, SeqNum { value: 4 });
    exec.register_next_key_step(21, key);
    assert(exec.token_coherent());
}

/// Wrapper-level multi-step flow:
/// register a key, register empty deps for a task, then complete and signal.
pub proof fn harness_wrapper_dependency_flow() {
    let tracked mut exec = VerifiedVdcExec::initialize_for_proof(SeqNum { value: INITIAL_VERSION });
    let key = (ObjId { id: 3 }, SeqNum { value: 5 });
    exec.register_next_key_step(31, key);

    let empty_deps = Set::<ObjKey>::empty();
    exec.register_task_deps_step(40, empty_deps);

    let next_keys = set! { key };
    exec.complete_and_signal_step(40, next_keys);

    assert(exec.token_coherent());
}

/// Contract-level flow:
/// prepare deps, acquire execution permit when ready, then complete via permit.
pub proof fn harness_schedule_exec_contract_flow() {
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

/// Notify/await-specific scheduler lemma discharges the tool-agnostic
/// readiness contract, then execution uses the high-level schedule API.
pub proof fn harness_notify_await_ready_then_schedule_exec() {
    let tracked mut exec = VerifiedVdcExec::initialize_for_proof(SeqNum { value: INITIAL_VERSION });

    let key = (ObjId { id: 34 }, SeqNum { value: 9 });
    exec.register_next_key_step(1200, key);

    exec.schedule_prepare_step(1201, Set::<ObjKey>::empty());
    exec.complete_and_signal_step(1201, set! { key });

    assert(!exec.task_predecessors_tok@.value().contains_key(1202));
    exec.schedule_prepare_step(1202, set! { key });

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
    assert(exec.ready_to_execute(1202));
    exec.schedule_exec_when_ready_step(1202, Set::<ObjKey>::empty());

    assert(exec.completed_tasks_tok@.value().contains(1202));
    assert(exec.token_coherent());
}

/// Executable harness for the first `atomic_with_ghost!` linearization point.
pub fn harness_wrapper_register_next_key_linearized_exec() {
    let mut exec = VerifiedVdcExec::initialize_for_exec(SeqNum { value: INITIAL_VERSION });
    let key = (ObjId { id: 4 }, SeqNum { value: 6 });

    proof {
        assert(exec.token_coherent());
        assert(!exec.next_writer_tok@.value().contains_key(key));
    }

    exec.register_next_key_linearized(51, key);

    proof {
        assert(exec.token_coherent());
        assert(exec.next_writer_tok@.value().contains_key(key));
        assert(exec.notify_state_tok@.value().contains_key(key));
    }
}

/// End-to-end executable flow using only linearized wrapper methods.
pub fn harness_wrapper_linearized_dependency_flow_exec() {
    let mut exec = VerifiedVdcExec::initialize_for_exec(SeqNum { value: INITIAL_VERSION });
    let key = (ObjId { id: 5 }, SeqNum { value: 7 });

    exec.register_next_key_linearized(61, key);

    let ghost empty_deps = Set::<ObjKey>::empty();
    exec.register_task_deps_linearized(62, Ghost(empty_deps));

    let ghost next_keys = set! { key };
    exec.complete_and_signal_linearized(62, Ghost(next_keys));

    proof {
        assert(exec.token_coherent());
        assert(exec.completed_tasks_tok@.value().contains(62));
    }
}

/// Runtime-facing schedule API harness:
/// `schedule_exec_linearized` is used as the standalone execution entrypoint.
pub fn harness_schedule_exec_linearized_exec() {
    let mut exec = VerifiedVdcExec::initialize_for_exec(SeqNum { value: INITIAL_VERSION });
    let key = (ObjId { id: 6 }, SeqNum { value: 8 });

    exec.register_next_key_linearized(1300, key);

    let ghost no_deps = Set::<ObjKey>::empty();
    let ghost signal_key = set! { key };
    exec.schedule_exec_linearized(1301, Ghost(no_deps), Ghost(signal_key));

    proof {
        assert(exec.token_coherent());
        assert(exec.task_predecessors_tok@.value().contains_key(1301));
        assert(exec.completed_tasks_tok@.value().contains(1301));
    }
}

/// Runtime-facing callback schedule API harness:
/// `schedule_exec_with_body_linearized` invokes explicit await + callback + notify.
pub fn harness_schedule_exec_with_body_linearized_exec() {
    let mut exec = VerifiedVdcExec::initialize_for_exec(SeqNum { value: INITIAL_VERSION });
    let key = (ObjId { id: 7 }, SeqNum { value: 9 });

    exec.register_next_key_linearized(1310, key);

    let ghost no_deps = Set::<ObjKey>::empty();
    let ghost signal_key = set! { key };
    let mut body = HarnessExecBody { called: false };
    exec.schedule_exec_with_body_linearized(1311, Ghost(no_deps), Ghost(signal_key), &mut body);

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

/// Multi-object `get_prior_dependency_and_update` proof step.
pub proof fn harness_multi_object_get_prior_step(obj_versions: Seq<(ObjId, SeqNum)>)
    requires
        obj_versions.len() >= 2,
        get_prior_deps::max_seq_num(obj_versions).value < u64::MAX,
{
    let tracked mut exec = VerifiedVdcExec::initialize_for_proof(SeqNum { value: INITIAL_VERSION });

    let (_prior_keys, next_keys) = exec.get_prior_dependency_and_update_tokens_step(
        70,
        obj_versions,
        false,
        false,
    );

    assert(next_keys.len() == obj_versions.len());
    assert(exec.token_coherent());
}

/// Executable harness for linearized `get_prior_dependency_and_update`.
pub fn harness_wrapper_linearized_get_prior_exec(obj_versions: Ghost<Seq<(ObjId, SeqNum)>>)
    requires
        obj_versions@.len() >= 2,
        get_prior_deps::max_seq_num(obj_versions@).value < u64::MAX,
{
    let mut exec = VerifiedVdcExec::initialize_for_exec(SeqNum { value: INITIAL_VERSION });
    let res = exec.get_prior_dependency_and_update_linearized(71, obj_versions, false, false);

    proof {
        assert(exec.token_coherent());
        assert(res@.1.len() == obj_versions@.len());
    }
}

/// Concrete multi-object proof harness with no caller preconditions.
pub proof fn harness_multi_object_get_prior_step_concrete() {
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
    harness_multi_object_get_prior_step(obj_versions);
}

/// Concrete executable harness with no caller preconditions.
pub fn harness_wrapper_linearized_get_prior_exec_concrete() {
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

    harness_wrapper_linearized_get_prior_exec(obj_versions);
}

/// Concrete proof harness for `ignore_prior = true`.
pub proof fn harness_get_prior_ignore_prior_step_concrete() {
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
    let (prior_keys, next_keys) = exec.get_prior_dependency_and_update_tokens_step(
        72,
        obj_versions,
        true,
        false,
    );
    assert(prior_keys.len() == 0);
    assert(next_keys.len() == obj_versions.len());
    assert(exec.token_coherent());
}

/// Concrete proof harness for `ignore_next = true`.
pub proof fn harness_get_prior_ignore_next_step_concrete() {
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
    let (_prior_keys, next_keys) = exec.get_prior_dependency_and_update_tokens_step(
        73,
        obj_versions,
        false,
        true,
    );
    assert(next_keys.len() == 0);
    assert(exec.token_coherent());
}

/// Concrete executable harness for `ignore_prior = true`.
pub fn harness_wrapper_linearized_get_prior_ignore_prior_exec_concrete() {
    let obj_versions = Ghost(
        Seq::<(ObjId, SeqNum)>::empty().push((ObjId { id: 50 }, SeqNum { value: 14 })).push(
            (ObjId { id: 51 }, SeqNum { value: 15 }),
        ),
    );

    proof {
        assert(obj_versions@.len() == 2);
        assert forall|i: int| 0 <= i < obj_versions@.len() implies obj_versions@[i].1.value
            < u64::MAX by {
            if i == 0 {
                assert(obj_versions@[i].1.value == 14);
            } else {
                assert(i == 1);
                assert(obj_versions@[i].1.value == 15);
            }
        }
        get_prior_deps::lemma_max_seq_num_lt_u64_max(obj_versions@);
    }

    let mut exec = VerifiedVdcExec::initialize_for_exec(SeqNum { value: INITIAL_VERSION });
    let res = exec.get_prior_dependency_and_update_linearized(74, obj_versions, true, false);
    proof {
        assert(exec.token_coherent());
        assert(res@.0.len() == 0);
        assert(res@.1.len() == obj_versions@.len());
    }
}

/// Concrete executable harness for `ignore_next = true`.
pub fn harness_wrapper_linearized_get_prior_ignore_next_exec_concrete() {
    let obj_versions = Ghost(
        Seq::<(ObjId, SeqNum)>::empty().push((ObjId { id: 60 }, SeqNum { value: 16 })).push(
            (ObjId { id: 61 }, SeqNum { value: 17 }),
        ),
    );

    proof {
        assert(obj_versions@.len() == 2);
        assert forall|i: int| 0 <= i < obj_versions@.len() implies obj_versions@[i].1.value
            < u64::MAX by {
            if i == 0 {
                assert(obj_versions@[i].1.value == 16);
            } else {
                assert(i == 1);
                assert(obj_versions@[i].1.value == 17);
            }
        }
        get_prior_deps::lemma_max_seq_num_lt_u64_max(obj_versions@);
    }

    let mut exec = VerifiedVdcExec::initialize_for_exec(SeqNum { value: INITIAL_VERSION });
    let res = exec.get_prior_dependency_and_update_linearized(75, obj_versions, false, true);
    proof {
        assert(exec.token_coherent());
        assert(res@.1.len() == 0);
    }
}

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
