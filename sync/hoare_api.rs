// Copyright (c) Mysten Labs, Inc.
// SPDX-License-Identifier: Apache-2.0
//! Canonical Hoare-triple API for verified deterministic execution.
//!
//! This module exposes exactly three operations with explicit
//! `{Precondition} operation {Postcondition}` contracts:
//!
//! | Operation            | Kind       | Purpose                                  |
//! |----------------------|------------|------------------------------------------|
//! | `register_objects`   | proof+exec | Register object versions, get prior/next |
//! | `schedule`           | exec       | Full lifecycle with body callback         |
//! | `schedule_when_ready`| proof      | Execute once readiness is established    |
//!
//! All other transition wrappers are internal to `vdc_core`.
use crate::get_prior_deps;
use crate::sync::vdc_core::{ScheduleExecBody, VerifiedVdcExec};
use crate::types::*;
use vstd::map::Map;
use vstd::prelude::*;
use vstd::set::Set;

verus! {

impl VerifiedVdcExec {
    // ========================================================================
    // (1) register_objects — version-stamped dependency registration
    // ========================================================================
    /// Register all object versions in the next-writer map and return
    /// prior dependency keys and next signaling keys.
    ///
    /// ## Hoare triple
    ///
    /// ```text
    /// { token_coherent(self)
    ///   /\ obj_versions.len() > 0
    ///   /\ max_seq_num(obj_versions) < u64::MAX }
    ///
    ///   (prior_keys, next_keys) := register_objects(task_id, obj_versions,
    ///                                               ignore_prior, ignore_next)
    ///
    /// { token_coherent(self)
    ///   /\ get_prior_deps_post(old_map, new_map, obj_versions,
    ///                          initial_version, ignore_prior, ignore_next,
    ///                          prior_keys, next_keys) }
    /// ```
    pub proof fn register_objects(
        tracked &mut self,
        task_id: TaskId,
        obj_versions: Seq<(ObjId, SeqNum)>,
        ignore_prior: bool,
        ignore_next: bool,
    ) -> (res: (Seq<ObjKey>, Seq<ObjKey>))
        requires
            old(self).token_coherent(),
            obj_versions.len() > 0,
            get_prior_deps::max_seq_num(obj_versions).value < u64::MAX,
        ensures
            self.token_coherent(),
            self.task_predecessors_tok@.value() == old(self).task_predecessors_tok@.value(),
            self.completed_tasks_tok@.value() == old(self).completed_tasks_tok@.value(),
            self.initial_version_ghost@ == old(self).initial_version_ghost@,
            get_prior_deps::get_prior_deps_post(
                old(self).next_writer_tok@.value(),
                self.next_writer_tok@.value(),
                obj_versions,
                old(self).initial_version_ghost@,
                ignore_prior,
                ignore_next,
                res.0,
                res.1,
            ),
    {
        Self::register_objects_tokens_core(
            self.inst.borrow(),
            self.next_writer_tok.borrow_mut(),
            self.notify_state_tok.borrow_mut(),
            self.task_predecessors_tok.borrow(),
            self.completed_tasks_tok.borrow(),
            self.initial_version_ghost@,
            task_id,
            obj_versions,
            ignore_prior,
            ignore_next,
        )
    }

    /// Executable version of `register_objects`.
    ///
    /// Runtime-facing entry point operating on concrete `Vec`s.
    /// The postcondition is weaker (ignore-flag guarantees only) because the
    /// exec path goes through trusted adapters.
    ///
    /// ## Hoare triple
    ///
    /// ```text
    /// { obj_versions.len() > 0 /\ max_seq_num(obj_versions) < u64::MAX }
    ///
    ///   (prior, next) := register_objects_exec(task_id, obj_versions,
    ///                                          ignore_prior, ignore_next)
    ///
    /// { ignore_prior ==> prior.len() == 0
    ///   /\ ignore_next ==> next.len() == 0 }
    /// ```
    pub fn register_objects_exec(
        &mut self,
        task_id: TaskId,
        obj_versions: Vec<(ObjId, SeqNum)>,
        ignore_prior: bool,
        ignore_next: bool,
    ) -> (res: (Vec<ObjKey>, Vec<ObjKey>))
        requires
            obj_versions@.len() > 0,
            get_prior_deps::max_seq_num(obj_versions@).value < u64::MAX,
        ensures
            ignore_prior ==> res.0@.len() == 0,
            ignore_next ==> res.1@.len() == 0,
    {
        self.get_prior_dependency_and_update_exec(task_id, obj_versions, ignore_prior, ignore_next)
    }

    // ========================================================================
    // (2) schedule — full lifecycle with body callback
    // ========================================================================
    /// Full task lifecycle: register deps, await, execute body, complete,
    /// and signal next keys.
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
    // (3) schedule_when_ready — proof-only execution gate
    // ========================================================================
    /// Execute and signal once readiness has been established by a
    /// scheduler-specific lemma (e.g. notify/await).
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
        // readiness implies all prior deps are signaled
        assert(old(self).task_predecessors_tok@.value().contains_key(task_id));
        assert forall|k: ObjKey|
            old(self).task_predecessors_tok@.value()[task_id].contains(k) implies old(
            self,
        ).notify_state_tok@.value().contains_key(k) && old(self).notify_state_tok@.value()[k]
            == NotifyState::Signaled by {
            // from ready_to_execute_in_sync_state
        }
        self.complete_and_signal_step(task_id, next_keys);
    }
}

} // verus!
