// Copyright (c) Mysten Labs, Inc.
// SPDX-License-Identifier: Apache-2.0
//! Reusable verified execution wrapper for the `{await; exec; notify}` pattern.
//!
//! `VerifiedSyncExec` composes runtime adapters with VerusSync ghost tokens
//! and exposes two canonical Hoare-triple operations:
//!
//! | Operation            | Kind  | Purpose                                    |
//! |----------------------|-------|--------------------------------------------|
//! | `schedule`           | exec  | Full lifecycle with body callback           |
//! | `schedule_when_ready`| proof | Execute once readiness is established      |
//!
//! Application-specific registration logic (e.g. multi-object versioned
//! dependencies) belongs in separate modules that extend `VerifiedSyncExec`
//! via additional `impl` blocks.
use crate::sync::runtime_adapters::{TrustedMapAdapter, TrustedNotifyAdapter};
use crate::sync::sync_sm;
use crate::types::*;
use vstd::map::Map;
use vstd::prelude::*;
use vstd::set::Set;

verus! {

// ============================================================================
// Callback trait for business execution
// ============================================================================
/// Callback interface for business execution inside the schedule wrapper.
pub trait ScheduleExecBody {
    fn run(&mut self);
}

// ============================================================================
// Core struct
// ============================================================================
/// Verified wrapper composing runtime adapters with VerusSync ghost tokens.
///
/// Fields are `pub` so that extension modules (e.g. application-specific
/// registration, refinement bridges, harnesses) can access tokens for
/// proof obligations.
pub struct VerifiedSyncExec {
    pub map_rt: TrustedMapAdapter,
    pub notify_rt: TrustedNotifyAdapter,
    pub initial_version_ghost: Ghost<SeqNum>,
    pub inst: Tracked<sync_sm::SyncSM::Instance>,
    pub next_writer_tok: Tracked<sync_sm::SyncSM::next_writer>,
    pub notify_state_tok: Tracked<sync_sm::SyncSM::notify_state>,
    pub task_predecessors_tok: Tracked<sync_sm::SyncSM::task_predecessors>,
    pub completed_tasks_tok: Tracked<sync_sm::SyncSM::completed_tasks>,
}

// ============================================================================
// Invariants and predicates
// ============================================================================
impl VerifiedSyncExec {
    /// All tracked tokens belong to the same state-machine instance.
    pub open spec fn token_coherent(self) -> bool {
        &&& self.next_writer_tok@.instance_id() == self.inst@.id()
        &&& self.notify_state_tok@.instance_id() == self.inst@.id()
        &&& self.task_predecessors_tok@.instance_id() == self.inst@.id()
        &&& self.completed_tasks_tok@.instance_id() == self.inst@.id()
    }

    /// Tool-agnostic readiness predicate: all predecessor keys are signaled.
    pub open spec fn ready_to_execute(self, task_id: TaskId) -> bool {
        sync_sm::ready_to_execute_from_maps(
            self.notify_state_tok@.value(),
            self.task_predecessors_tok@.value(),
            task_id,
        )
    }

    // ========================================================================
    // Constructors
    // ========================================================================
    /// Proof-only constructor — adapters are stubs that never execute.
    pub proof fn initialize_for_proof(initial_version: SeqNum) -> (tracked result: Self)
        ensures
            result.token_coherent(),
            result.next_writer_tok@.value() == Map::<ObjKey, TaskId>::empty(),
            result.notify_state_tok@.value() == Map::<ObjKey, NotifyState>::empty(),
            result.task_predecessors_tok@.value() == Map::<TaskId, Set<ObjKey>>::empty(),
            result.completed_tasks_tok@.value() == Set::<TaskId>::empty(),
    {
        let tracked (
            Tracked(inst),
            Tracked(next_writer_tok),
            Tracked(notify_state_tok),
            Tracked(task_predecessors_tok),
            Tracked(completed_tasks_tok),
        ) = sync_sm::SyncSM::Instance::initialize(initial_version);

        VerifiedSyncExec {
            map_rt: TrustedMapAdapter::stub_for_proof(),
            notify_rt: TrustedNotifyAdapter::stub_for_proof(),
            initial_version_ghost: Ghost(initial_version),
            inst: Tracked(inst),
            next_writer_tok: Tracked(next_writer_tok),
            notify_state_tok: Tracked(notify_state_tok),
            task_predecessors_tok: Tracked(task_predecessors_tok),
            completed_tasks_tok: Tracked(completed_tasks_tok),
        }
    }

    /// Executable constructor — adapters are backed by real data structures.
    pub fn initialize_for_exec(initial_version: SeqNum) -> (result: Self)
        ensures
            result.token_coherent(),
            result.next_writer_tok@.value() == Map::<ObjKey, TaskId>::empty(),
            result.notify_state_tok@.value() == Map::<ObjKey, NotifyState>::empty(),
            result.task_predecessors_tok@.value() == Map::<TaskId, Set<ObjKey>>::empty(),
            result.completed_tasks_tok@.value() == Set::<TaskId>::empty(),
    {
        let tracked (
            Tracked(inst),
            Tracked(next_writer_tok),
            Tracked(notify_state_tok),
            Tracked(task_predecessors_tok),
            Tracked(completed_tasks_tok),
        ) = sync_sm::SyncSM::Instance::initialize(initial_version);

        VerifiedSyncExec {
            map_rt: TrustedMapAdapter::new(),
            notify_rt: TrustedNotifyAdapter::new(),
            initial_version_ghost: Ghost(initial_version),
            inst: Tracked(inst),
            next_writer_tok: Tracked(next_writer_tok),
            notify_state_tok: Tracked(notify_state_tok),
            task_predecessors_tok: Tracked(task_predecessors_tok),
            completed_tasks_tok: Tracked(completed_tasks_tok),
        }
    }

    // ========================================================================
    // Transition wrappers
    // ========================================================================
    /// Transition: allocate a synchronization point `(obj_id, version)`.
    ///
    /// Entry-or-insert semantics: if the key already exists the state is
    /// unchanged; otherwise the key is inserted with `task_id` as owner
    /// and a `Pending` notify entry is created.
    pub(crate) proof fn register_next_key_step(tracked &mut self, task_id: TaskId, key: ObjKey)
        requires
            old(self).token_coherent(),
        ensures
            self.token_coherent(),
            self.next_writer_tok@.value() == if old(self).next_writer_tok@.value().contains_key(
                key,
            ) {
                old(self).next_writer_tok@.value()
            } else {
                old(self).next_writer_tok@.value().insert(key, task_id)
            },
            self.notify_state_tok@.value() == if old(self).next_writer_tok@.value().contains_key(
                key,
            ) {
                old(self).notify_state_tok@.value()
            } else {
                old(self).notify_state_tok@.value().insert(key, NotifyState::Pending)
            },
            self.next_writer_tok@.value().contains_key(key),
            !old(self).next_writer_tok@.value().contains_key(key)
                ==> self.notify_state_tok@.value().contains_key(key),
            self.task_predecessors_tok@.value() == old(self).task_predecessors_tok@.value(),
            self.completed_tasks_tok@.value() == old(self).completed_tasks_tok@.value(),
            self.initial_version_ghost@ == old(self).initial_version_ghost@,
            forall|k: ObjKey|
                old(self).next_writer_tok@.value().contains_key(k)
                    ==> self.next_writer_tok@.value().contains_key(k),
            forall|k: ObjKey|
                old(self).notify_state_tok@.value().contains_key(k)
                    ==> self.notify_state_tok@.value().contains_key(k),
    {
        self.inst.borrow().register_next_key(
            task_id,
            key,
            self.next_writer_tok.borrow_mut(),
            self.notify_state_tok.borrow_mut(),
        );
    }

    /// Transition: register predecessor dependencies for a task.
    pub(crate) proof fn register_task_deps_step(
        tracked &mut self,
        task_id: TaskId,
        deps: Set<ObjKey>,
    )
        requires
            old(self).token_coherent(),
            !old(self).task_predecessors_tok@.value().contains_key(task_id),
            forall|k: ObjKey|
                deps.contains(k) ==> old(self).notify_state_tok@.value().contains_key(k),
        ensures
            self.token_coherent(),
            self.task_predecessors_tok@.value() == old(self).task_predecessors_tok@.value().insert(
                task_id,
                deps,
            ),
            self.task_predecessors_tok@.value().contains_key(task_id),
            self.task_predecessors_tok@.value()[task_id] == deps,
            self.notify_state_tok@.value() == old(self).notify_state_tok@.value(),
            self.completed_tasks_tok@.value() == old(self).completed_tasks_tok@.value(),
    {
        self.inst.borrow().register_task_deps(
            task_id,
            deps,
            self.notify_state_tok.borrow(),
            self.task_predecessors_tok.borrow_mut(),
        );
    }

    /// Transition: mark task complete and signal its successor keys.
    pub(crate) proof fn complete_and_signal_step(
        tracked &mut self,
        task_id: TaskId,
        next_keys: Set<ObjKey>,
    )
        requires
            old(self).token_coherent(),
            old(self).task_predecessors_tok@.value().contains_key(task_id),
            forall|k: ObjKey|
                old(self).task_predecessors_tok@.value()[task_id].contains(k) ==> old(
                    self,
                ).notify_state_tok@.value().contains_key(k) && old(
                    self,
                ).notify_state_tok@.value()[k] == NotifyState::Signaled,
            forall|k: ObjKey|
                next_keys.contains(k) ==> old(self).notify_state_tok@.value().contains_key(k),
        ensures
            self.token_coherent(),
            self.task_predecessors_tok@.value() == old(self).task_predecessors_tok@.value(),
            self.completed_tasks_tok@.value() == old(self).completed_tasks_tok@.value().insert(
                task_id,
            ),
            self.completed_tasks_tok@.value().contains(task_id),
            forall|k: ObjKey|
                next_keys.contains(k) ==> self.notify_state_tok@.value().contains_key(k)
                    && self.notify_state_tok@.value()[k] == NotifyState::Signaled,
    {
        self.inst.borrow().complete_and_signal(
            task_id,
            next_keys,
            self.notify_state_tok.borrow_mut(),
            self.task_predecessors_tok.borrow(),
            self.completed_tasks_tok.borrow_mut(),
        );
    }

    // ========================================================================
    // (1) schedule — full lifecycle with body callback
    // ========================================================================
    /// Full task lifecycle: register deps, await, execute body, complete,
    /// and signal successor keys.
    ///
    /// ## Hoare triple
    ///
    /// ```text
    /// { token_coherent(self)
    ///   /\ !task_predecessors.contains_key(task_id)
    ///   /\ forall k in deps: notify_state.contains_key(k)
    ///                        /\ notify_state[k] == Signaled
    ///   /\ forall k in next_keys: notify_state.contains_key(k) }
    ///
    ///   schedule(task_id, deps, next_keys, body)
    ///
    /// { token_coherent(self)
    ///   /\ task_predecessors.contains_key(task_id)
    ///   /\ task_predecessors[task_id] == deps
    ///   /\ task_id in completed_tasks
    ///   /\ forall k in next_keys: notify_state[k] == Signaled }
    /// ```
    pub fn schedule(
        &mut self,
        task_id: TaskId,
        deps: Ghost<Set<ObjKey>>,
        next_keys: Ghost<Set<ObjKey>>,
        exec_body: &mut impl ScheduleExecBody,
    )
        requires
            old(self).token_coherent(),
            !old(self).task_predecessors_tok@.value().contains_key(task_id),
            forall|k: ObjKey|
                deps@.contains(k) ==> old(self).notify_state_tok@.value().contains_key(k) && old(
                    self,
                ).notify_state_tok@.value()[k] == NotifyState::Signaled,
            forall|k: ObjKey|
                next_keys@.contains(k) ==> old(self).notify_state_tok@.value().contains_key(k),
        ensures
            self.token_coherent(),
            self.task_predecessors_tok@.value().contains_key(task_id),
            self.task_predecessors_tok@.value()[task_id] == deps@,
            self.completed_tasks_tok@.value().contains(task_id),
            forall|k: ObjKey|
                next_keys@.contains(k) ==> self.notify_state_tok@.value().contains_key(k)
                    && self.notify_state_tok@.value()[k] == NotifyState::Signaled,
    {
        // Phase 1: register dependencies
        let ghost notify_before = self.notify_state_tok@.value();
        proof {
            self.inst.borrow().register_task_deps(
                task_id,
                deps@,
                self.notify_state_tok.borrow(),
                self.task_predecessors_tok.borrow_mut(),
            );
        }

        // Phase 2: await (trusted adapter)
        proof {
            assert(self.notify_state_tok@.value() == notify_before);
            assert forall|k: ObjKey|
                self.task_predecessors_tok@.value()[task_id].contains(
                    k,
                ) implies self.notify_state_tok@.value().contains_key(k)
                && self.notify_state_tok@.value()[k] == NotifyState::Signaled by {
                assert(self.task_predecessors_tok@.value()[task_id] == deps@);
                assert(deps@.contains(k));
            }
        }
        let ghost await_deps = self.task_predecessors_tok@.value()[task_id];
        self.notify_rt.await_set_exec(Ghost(await_deps));

        // Phase 3: execute business logic
        exec_body.run();

        // Phase 4: complete and signal
        proof {
            assert forall|k: ObjKey|
                next_keys@.contains(k) implies self.notify_state_tok@.value().contains_key(k) by {
                assert(notify_before.contains_key(k));
            }
        }
        proof {
            self.inst.borrow().complete_and_signal(
                task_id,
                next_keys@,
                self.notify_state_tok.borrow_mut(),
                self.task_predecessors_tok.borrow(),
                self.completed_tasks_tok.borrow_mut(),
            );
        }
    }

    // ========================================================================
    // (2) schedule_when_ready — proof-only execution gate
    // ========================================================================
    /// Execute and signal once readiness has been established.
    ///
    /// ## Hoare triple
    ///
    /// ```text
    /// { token_coherent(self)
    ///   /\ ready_to_execute(self, task_id)
    ///   /\ forall k in next_keys: notify_state.contains_key(k) }
    ///
    ///   schedule_when_ready(task_id, next_keys)
    ///
    /// { token_coherent(self)
    ///   /\ task_id in completed_tasks
    ///   /\ forall k in next_keys: notify_state[k] == Signaled }
    /// ```
    pub proof fn schedule_when_ready(tracked &mut self, task_id: TaskId, next_keys: Set<ObjKey>)
        requires
            old(self).token_coherent(),
            old(self).ready_to_execute(task_id),
            forall|k: ObjKey|
                next_keys.contains(k) ==> old(self).notify_state_tok@.value().contains_key(k),
        ensures
            self.token_coherent(),
            self.task_predecessors_tok@.value() == old(self).task_predecessors_tok@.value(),
            self.completed_tasks_tok@.value() == old(self).completed_tasks_tok@.value().insert(
                task_id,
            ),
            self.completed_tasks_tok@.value().contains(task_id),
            forall|k: ObjKey|
                next_keys.contains(k) ==> self.notify_state_tok@.value().contains_key(k)
                    && self.notify_state_tok@.value()[k] == NotifyState::Signaled,
    {
        assert(old(self).task_predecessors_tok@.value().contains_key(task_id));
        assert forall|k: ObjKey|
            old(self).task_predecessors_tok@.value()[task_id].contains(k) implies old(
            self,
        ).notify_state_tok@.value().contains_key(k) && old(self).notify_state_tok@.value()[k]
            == NotifyState::Signaled by {
            // from ready_to_execute_from_maps
        }
        self.complete_and_signal_step(task_id, next_keys);
    }
}

} // verus!
