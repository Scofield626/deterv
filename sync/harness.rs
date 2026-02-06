// Copyright (c) Mysten Labs, Inc.
// SPDX-License-Identifier: Apache-2.0
//! Phase A harness entry points for incremental interleaving proofs.
use crate::get_prior_deps;
use crate::sync::vdc_exec::VerifiedVdcExec;
use crate::sync::vdc_sm;
use crate::types::*;
use vstd::prelude::*;

verus! {

/// Initial placeholder harness used to keep the module wired while we add
/// transition-level concurrent scenarios in later phases.
pub proof fn harness_phase_a_scaffold() {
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
    let tracked mut exec = VerifiedVdcExec::initialize_phase_a(SeqNum { value: INITIAL_VERSION });
    assert(exec.token_coherent());
    let key = (ObjId { id: 2 }, SeqNum { value: 4 });
    exec.register_next_key_step(21, key);
    assert(exec.token_coherent());
}

/// Wrapper-level multi-step flow:
/// register a key, register empty deps for a task, then complete and signal.
pub proof fn harness_wrapper_phase_a_flow() {
    let tracked mut exec = VerifiedVdcExec::initialize_phase_a(SeqNum { value: INITIAL_VERSION });
    let key = (ObjId { id: 3 }, SeqNum { value: 5 });
    exec.register_next_key_step(31, key);

    let empty_deps = Set::<ObjKey>::empty();
    exec.register_task_deps_step(40, empty_deps);

    let next_keys = set! { key };
    exec.complete_and_signal_step(40, next_keys);

    assert(exec.token_coherent());
}

/// Executable harness for the first `atomic_with_ghost!` linearization point.
pub fn harness_wrapper_register_next_key_linearized_exec() {
    let mut exec = VerifiedVdcExec::initialize_phase_a_exec(SeqNum { value: INITIAL_VERSION });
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
pub fn harness_wrapper_linearized_phase_a_flow_exec() {
    let mut exec = VerifiedVdcExec::initialize_phase_a_exec(SeqNum { value: INITIAL_VERSION });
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

/// Phase B harness: multi-object `get_prior_dependency_and_update` proof step.
pub proof fn harness_phase_b_multi_object_step(obj_versions: Seq<(ObjId, SeqNum)>)
    requires
        obj_versions.len() >= 2,
        get_prior_deps::max_seq_num(obj_versions).value < u64::MAX,
{
    let tracked mut exec = VerifiedVdcExec::initialize_phase_a(SeqNum { value: INITIAL_VERSION });

    let (_prior_keys, next_keys) = exec.get_prior_dependency_and_update_phase_b_step(
        70,
        obj_versions,
        false,
        false,
    );

    assert(next_keys.len() == obj_versions.len());
    assert(exec.token_coherent());
}

} // verus!
