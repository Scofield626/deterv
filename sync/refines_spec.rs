// Copyright (c) Mysten Labs, Inc.
// SPDX-License-Identifier: Apache-2.0
//! Refinement bridge skeleton from VerusSync state to existing spec models.
use crate::concurrent_map::ConcurrentMapSpec;
use crate::get_prior_deps::DependencyControllerSpec;
use crate::sync::vdc_sm;
use crate::task_ordering::TaskState;
use crate::types::*;
use vstd::prelude::*;

verus! {

pub open spec fn abs_dep_controller(s: vdc_sm::VdcSM::State) -> DependencyControllerSpec {
    DependencyControllerSpec {
        obj_task_map: ConcurrentMapSpec { contents: s.next_writer },
        initial_version: s.initial_version,
    }
}

pub open spec fn abs_task_state(s: vdc_sm::VdcSM::State) -> TaskState {
    TaskState {
        notify_states: s.notify_state,
        completed_tasks: s.completed_tasks,
        task_predecessors: s.task_predecessors,
    }
}

/// Phase A bridge lemma: sync ordering predicate implies the existing
/// task-ordering invariant after abstraction.
pub proof fn lemma_abs_task_state_ordering_from_sync(s: vdc_sm::VdcSM::State)
    requires
        vdc_sm::ordering_preserved(s),
    ensures
        abs_task_state(s).ordering_preserved(),
{
    assert forall|task_id: TaskId| abs_task_state(s).completed_tasks.contains(task_id) implies {
        abs_task_state(s).task_predecessors.contains_key(task_id) && {
            let prior = abs_task_state(s).task_predecessors[task_id];
            forall|k: ObjKey|
                prior.contains(k) ==> abs_task_state(s).notify_states.contains_key(k)
                    && abs_task_state(s).notify_states[k] == NotifyState::Signaled
        }
    } by {
        assert(s.completed_tasks.contains(task_id));
        assert(vdc_sm::ordering_preserved(s));
        assert(s.task_predecessors.contains_key(task_id));
        let prior_sync = s.task_predecessors.index(task_id);
        assert(abs_task_state(s).task_predecessors[task_id] == prior_sync);

        assert forall|k: ObjKey|
            abs_task_state(s).task_predecessors[task_id].contains(k) implies abs_task_state(
            s,
        ).notify_states.contains_key(k) && abs_task_state(s).notify_states[k]
            == NotifyState::Signaled by {
            assert(prior_sync.contains(k));
            assert(s.notify_state.contains_key(k));
            assert(s.notify_state.index(k) == NotifyState::Signaled);
            assert(abs_task_state(s).notify_states[k] == NotifyState::Signaled);
        }
    }
}

} // verus!
