// Copyright (c) Mysten Labs, Inc.
// SPDX-License-Identifier: Apache-2.0
//! Task ordering verification - specification-based approach.
//!
//! This module specifies the async task ordering pattern:
//!   spawn → get_prior_dependency_and_update → await prior → execute → notify next
//!
//! The specification proves that this pattern guarantees correct execution order.
use super::types::*;
use vstd::map::Map;
use vstd::prelude::*;
use vstd::set::Set;

verus! {

// =============================================================================
// TASK ORDERING SPECIFICATION
// =============================================================================
/// State representing the task ordering system
pub struct TaskState {
    /// Map from ObjKey to its notification state (Pending or Signaled)
    pub notify_states: Map<ObjKey, NotifyState>,
    /// Set of tasks that have completed execution
    pub completed_tasks: Set<TaskId>,
    /// Map from task to its predecessor keys (dependencies)
    pub task_predecessors: Map<TaskId, Set<ObjKey>>,
}

impl TaskState {
    /// Create initial state
    pub open spec fn init() -> TaskState {
        TaskState {
            notify_states: Map::empty(),
            completed_tasks: Set::empty(),
            task_predecessors: Map::empty(),
        }
    }

    /// INVARIANT: Task ordering is preserved.
    /// A task can only be in completed_tasks if all its prior dependencies are Signaled.
    pub open spec fn ordering_preserved(self) -> bool {
        forall|task_id: TaskId|
            self.completed_tasks.contains(task_id) ==> {
                self.task_predecessors.contains_key(task_id) && {
                    let prior_keys = self.task_predecessors[task_id];
                    forall|k: ObjKey|
                        prior_keys.contains(k) ==> self.notify_states.contains_key(k)
                            && self.notify_states[k] == NotifyState::Signaled
                }
            }
    }

    // =========================================================================
    // STATE TRANSITIONS
    // =========================================================================
    /// Transition: Register a new notify handle in Pending state.
    /// Corresponds to entry_helper creating a new entry.
    pub open spec fn register_notify(self, key: ObjKey) -> TaskState {
        TaskState { notify_states: self.notify_states.insert(key, NotifyState::Pending), ..self }
    }

    /// Precondition for register_notify
    pub open spec fn can_register_notify(self, key: ObjKey) -> bool {
        !self.notify_states.contains_key(key)
    }

    /// Transition: Register dependencies for a task
    pub open spec fn register_task_deps(
        self,
        task_id: TaskId,
        prior_keys: Set<ObjKey>,
    ) -> TaskState {
        TaskState { task_predecessors: self.task_predecessors.insert(task_id, prior_keys), ..self }
    }

    /// Precondition for register_task_deps
    pub open spec fn can_register_task_deps(
        self,
        task_id: TaskId,
        prior_keys: Set<ObjKey>,
    ) -> bool {
        &&& !self.task_predecessors.contains_key(task_id)
        &&& forall|k: ObjKey| prior_keys.contains(k) ==> self.notify_states.contains_key(k)
    }

    /// Precondition for await_prior_deps: all priors must be Signaled
    pub open spec fn can_await_prior_deps(self, task_id: TaskId) -> bool {
        self.task_predecessors.contains_key(task_id) && {
            let prior_keys = self.task_predecessors[task_id];
            forall|k: ObjKey|
                prior_keys.contains(k) ==> self.notify_states.contains_key(k)
                    && self.notify_states[k] == NotifyState::Signaled
        }
    }

    /// Transition: Task completes and signals its notify handles
    pub open spec fn complete_and_notify(
        self,
        task_id: TaskId,
        next_keys: Set<ObjKey>,
    ) -> TaskState {
        TaskState {
            notify_states: self.notify_states.union_prefer_right(
                Map::new(|k: ObjKey| next_keys.contains(k), |k: ObjKey| NotifyState::Signaled),
            ),
            completed_tasks: self.completed_tasks.insert(task_id),
            ..self
        }
    }

    /// Precondition for complete_and_notify
    pub open spec fn can_complete_and_notify(
        self,
        task_id: TaskId,
        next_keys: Set<ObjKey>,
    ) -> bool {
        // Must have awaited all prior deps
        &&& self.can_await_prior_deps(task_id)
        // All next_keys must exist
        &&& forall|k: ObjKey| next_keys.contains(k) ==> self.notify_states.contains_key(k)
    }
}

// =============================================================================
// PROOFS
// =============================================================================
/// Lemma: initial state satisfies ordering invariant
pub proof fn lemma_init_preserves_ordering()
    ensures
        TaskState::init().ordering_preserved(),
{
    // Empty completed_tasks, so invariant trivially holds
}

/// Lemma: register_notify preserves ordering invariant
pub proof fn lemma_register_notify_preserves_ordering(s: TaskState, key: ObjKey)
    requires
        s.ordering_preserved(),
        s.can_register_notify(key),
    ensures
        s.register_notify(key).ordering_preserved(),
{
    // register_notify doesn't change completed_tasks, invariant preserved
}

/// Lemma: register_task_deps preserves ordering invariant
pub proof fn lemma_register_task_deps_preserves_ordering(
    s: TaskState,
    task_id: TaskId,
    prior_keys: Set<ObjKey>,
)
    requires
        s.ordering_preserved(),
        s.can_register_task_deps(task_id, prior_keys),
    ensures
        s.register_task_deps(task_id, prior_keys).ordering_preserved(),
{
    // Task not yet in completed_tasks, invariant preserved
}

/// Helper: union_prefer_right with Signaled entries preserves Signaled for existing keys.
proof fn lemma_union_prefer_right_preserves_signaled(
    notify_states: Map<ObjKey, NotifyState>,
    next_keys: Set<ObjKey>,
    key: ObjKey,
)
    requires
        notify_states.contains_key(key),
        notify_states[key] == NotifyState::Signaled,
    ensures
        notify_states.union_prefer_right(
            Map::new(|k: ObjKey| next_keys.contains(k), |k: ObjKey| NotifyState::Signaled),
        ).contains_key(key),
        notify_states.union_prefer_right(
            Map::new(|k: ObjKey| next_keys.contains(k), |k: ObjKey| NotifyState::Signaled),
        )[key] == NotifyState::Signaled,
{
    let added = Map::new(|k: ObjKey| next_keys.contains(k), |k: ObjKey| NotifyState::Signaled);
    let merged = notify_states.union_prefer_right(added);

    if added.contains_key(key) {
        // Key present in added map, value is Signaled
        assert(merged.contains_key(key));
        assert(added[key] == NotifyState::Signaled);
        assert(merged[key] == added[key]);
    } else {
        // Key only in original map, value preserved as Signaled
        assert(merged.contains_key(key));
        assert(merged[key] == notify_states[key]);
        assert(notify_states[key] == NotifyState::Signaled);
    }
}

/// Lemma: complete_and_notify preserves ordering invariant
/// This is the KEY lemma - proves that the execution pattern maintains ordering
pub proof fn lemma_complete_and_notify_preserves_ordering(
    s: TaskState,
    task_id: TaskId,
    next_keys: Set<ObjKey>,
)
    requires
        s.ordering_preserved(),
        s.can_complete_and_notify(task_id, next_keys),
    ensures
        s.complete_and_notify(task_id, next_keys).ordering_preserved(),
{
    let new_state = s.complete_and_notify(task_id, next_keys);
    assert(new_state.task_predecessors == s.task_predecessors);
    assert(new_state.completed_tasks == s.completed_tasks.insert(task_id));
    let added = Map::new(|k: ObjKey| next_keys.contains(k), |k: ObjKey| NotifyState::Signaled);
    let new_notify = s.notify_states.union_prefer_right(added);
    assert(new_state.notify_states == new_notify);

    assert forall|t: TaskId| new_state.completed_tasks.contains(t) implies {
        new_state.task_predecessors.contains_key(t) && {
            let prior_keys = new_state.task_predecessors[t];
            forall|k: ObjKey|
                prior_keys.contains(k) ==> new_state.notify_states.contains_key(k)
                    && new_state.notify_states[k] == NotifyState::Signaled
        }
    } by {
        if t == task_id {
            // New task: all prior deps were Signaled before completion
            assert(s.can_await_prior_deps(task_id));
            assert(s.task_predecessors.contains_key(task_id));
            let prior_keys = s.task_predecessors[task_id];

            assert(new_state.task_predecessors == s.task_predecessors);
            assert(new_state.task_predecessors.contains_key(task_id));
            assert forall|k: ObjKey|
                prior_keys.contains(k) implies new_state.notify_states.contains_key(k)
                && new_state.notify_states[k] == NotifyState::Signaled by {
                assert(s.notify_states.contains_key(k));
                assert(s.notify_states[k] == NotifyState::Signaled);
                lemma_union_prefer_right_preserves_signaled(s.notify_states, next_keys, k);
                assert(new_notify.contains_key(k));
                assert(new_notify[k] == NotifyState::Signaled);
                assert(new_state.notify_states.contains_key(k)) by {
                    assert(new_notify.contains_key(k));
                }
                assert(new_state.notify_states[k] == NotifyState::Signaled) by {
                    assert(new_notify[k] == NotifyState::Signaled);
                }
            }
        } else {
            // Existing task: ordering preserved in s, and Signaled values remain Signaled
            assert(s.completed_tasks.contains(t)) by {
                // insert contains t iff it was already in the set (since t != task_id)
                assert(new_state.completed_tasks.contains(t));
            }
            assert(s.task_predecessors.contains_key(t)) by {
                assert(s.ordering_preserved());
                assert(s.completed_tasks.contains(t));
            }
            assert(new_state.task_predecessors.contains_key(t)) by {
                assert(s.task_predecessors.contains_key(t));
            }
            let prior_keys = s.task_predecessors[t];

            assert forall|k: ObjKey|
                prior_keys.contains(k) implies new_state.notify_states.contains_key(k)
                && new_state.notify_states[k] == NotifyState::Signaled by {
                assert(s.ordering_preserved());
                assert(s.notify_states.contains_key(k));
                assert(s.notify_states[k] == NotifyState::Signaled);
                lemma_union_prefer_right_preserves_signaled(s.notify_states, next_keys, k);
                assert(new_notify.contains_key(k));
                assert(new_notify[k] == NotifyState::Signaled);
                assert(new_state.notify_states.contains_key(k)) by {
                    assert(new_notify.contains_key(k));
                }
                assert(new_state.notify_states[k] == NotifyState::Signaled) by {
                    assert(new_notify[k] == NotifyState::Signaled);
                }
            }
        }
    }
}

// =============================================================================
// MAPPING TO ACTUAL CODE
// =============================================================================
/// Documentation: How the state machine maps to proxy/core.rs code
///
/// ```text
/// // In spawn_stateful_txn (proxy/core.rs:524-660):
///
/// // 1. register_notify + register_task_deps
/// let (obj_ids, prior_handles, current_handles) =
///     Self::get_dependencies(...);
///
/// // 2. Check can_await_prior_deps (implicitly)
/// for prior_notify in prior_handles {
///     prior_notify.notified().await;  // Blocks until Signaled
/// }
///
/// // 3. Business logic (execution)
/// let execution_result = E::execute(...).await;
///
/// // 4. complete_and_notify
/// for notify in current_handles {
///     notify.notify_one();  // Signals waiting tasks
/// }
/// ```
pub open spec fn code_mapping_documentation() -> bool {
    true
}

} // verus!
