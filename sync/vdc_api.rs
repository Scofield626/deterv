// Copyright (c) Mysten Labs, Inc.
// SPDX-License-Identifier: Apache-2.0
//! Verified VDC API: struct, constructors, and three Hoare-triple operations.
//!
//! This module owns the `VerifiedVdcExec` type, its token-coherence
//! invariant, and the canonical `{P} op {Q}` entry points:
//!
//! | Operation            | Kind       | Purpose                                  |
//! |----------------------|------------|------------------------------------------|
//! | `register_objects`   | proof+exec | Register object versions, get prior/next |
//! | `schedule`           | exec       | Full lifecycle with body callback         |
//! | `schedule_when_ready`| proof      | Execute once readiness is established    |
use crate::concurrent_map::ConcurrentMapSpec;
use crate::get_prior_deps::{self, DependencyControllerSpec};
use crate::sync::runtime_adapters::{TrustedMapAdapter, TrustedNotifyAdapter};
use crate::sync::vdc_sm;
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
/// Fields are `pub(crate)` so that sibling modules (`refines_spec`, `harness`)
/// can access tokens for proof obligations, while external code must go
/// through the public API.
pub struct VerifiedVdcExec {
    pub(crate) map_rt: TrustedMapAdapter,
    pub(crate) notify_rt: TrustedNotifyAdapter,
    pub(crate) initial_version_ghost: Ghost<SeqNum>,
    pub(crate) inst: Tracked<vdc_sm::VdcSM::Instance>,
    pub(crate) next_writer_tok: Tracked<vdc_sm::VdcSM::next_writer>,
    pub(crate) notify_state_tok: Tracked<vdc_sm::VdcSM::notify_state>,
    pub(crate) task_predecessors_tok: Tracked<vdc_sm::VdcSM::task_predecessors>,
    pub(crate) completed_tasks_tok: Tracked<vdc_sm::VdcSM::completed_tasks>,
}

// ============================================================================
// Token coherence invariant
// ============================================================================
impl VerifiedVdcExec {
    /// All tracked tokens belong to the same state-machine instance.
    pub open spec fn token_coherent(self) -> bool {
        &&& self.next_writer_tok@.instance_id() == self.inst@.id()
        &&& self.notify_state_tok@.instance_id() == self.inst@.id()
        &&& self.task_predecessors_tok@.instance_id() == self.inst@.id()
        &&& self.completed_tasks_tok@.instance_id() == self.inst@.id()
    }

    /// Tool-agnostic readiness predicate: all predecessor keys are signaled.
    pub open spec fn ready_to_execute(self, task_id: TaskId) -> bool {
        vdc_sm::ready_to_execute_from_maps(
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
        ) = vdc_sm::VdcSM::Instance::initialize(initial_version);

        VerifiedVdcExec {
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
        ) = vdc_sm::VdcSM::Instance::initialize(initial_version);

        VerifiedVdcExec {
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
    // Private transition wrappers
    // ========================================================================
    /// Transition: register a single `(obj_id, version)` key in the next-writer map.
    ///
    /// Entry-or-insert semantics: if the key already exists the map is unchanged;
    /// otherwise the key is inserted with `task_id` as owner and a `Pending`
    /// notify entry is created.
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

    /// Transition: mark task complete and signal its next keys.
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
    // Multi-object helpers (used by register_objects)
    // ========================================================================
    /// Token-level helper: iteratively register `(obj_id, next_version)` keys.
    pub(crate) proof fn apply_next_version_keys_for_objects_tokens_step(
        tracked inst: &vdc_sm::VdcSM::Instance,
        tracked next_writer_tok: &mut vdc_sm::VdcSM::next_writer,
        tracked notify_state_tok: &mut vdc_sm::VdcSM::notify_state,
        task_id: TaskId,
        obj_versions: Seq<(ObjId, SeqNum)>,
        next_version: SeqNum,
    )
        requires
            old(next_writer_tok).instance_id() == inst.id(),
            old(notify_state_tok).instance_id() == inst.id(),
        ensures
            next_writer_tok.instance_id() == old(next_writer_tok).instance_id(),
            notify_state_tok.instance_id() == old(notify_state_tok).instance_id(),
            forall|k: ObjKey|
                old(next_writer_tok).value().contains_key(k)
                    ==> next_writer_tok.value().contains_key(k),
            forall|i: int|
                0 <= i < obj_versions.len() ==> next_writer_tok.value().contains_key(
                    (obj_versions[i].0, next_version),
                ),
        decreases obj_versions.len(),
    {
        if obj_versions.len() == 0 {
        } else {
            let ghost entry_next_writer = next_writer_tok.value();
            let key = (obj_versions[0].0, next_version);
            inst.register_next_key(task_id, key, next_writer_tok, notify_state_tok);

            let ghost after_register_next_writer = next_writer_tok.value();
            let rest = obj_versions.drop_first();
            Self::apply_next_version_keys_for_objects_tokens_step(
                inst,
                next_writer_tok,
                notify_state_tok,
                task_id,
                rest,
                next_version,
            );

            assert forall|i: int|
                0 <= i < obj_versions.len() implies next_writer_tok.value().contains_key(
                (obj_versions[i].0, next_version),
            ) by {
                if i == 0 {
                    assert(obj_versions[i].0 == obj_versions[0].0);
                    assert(after_register_next_writer.contains_key(key));
                    assert(next_writer_tok.value().contains_key(key));
                } else {
                    assert(0 <= i - 1 < rest.len());
                    assert(obj_versions[i] == rest[i - 1]);
                    assert(next_writer_tok.value().contains_key((rest[i - 1].0, next_version)));
                }
            }

            assert forall|k: ObjKey|
                entry_next_writer.contains_key(k) implies next_writer_tok.value().contains_key(
                k,
            ) by {
                assert(after_register_next_writer.contains_key(k));
                assert(next_writer_tok.value().contains_key(k));
            }
        }
    }

    /// Token-level proof core for `register_objects`.
    ///
    /// Computes prior/next keys via the spec model and applies next-key
    /// transitions, guaranteeing `get_prior_deps_post`.
    pub(crate) proof fn register_objects_tokens_core(
        tracked inst: &vdc_sm::VdcSM::Instance,
        tracked next_writer_tok: &mut vdc_sm::VdcSM::next_writer,
        tracked notify_state_tok: &mut vdc_sm::VdcSM::notify_state,
        tracked task_predecessors_tok: &vdc_sm::VdcSM::task_predecessors,
        tracked completed_tasks_tok: &vdc_sm::VdcSM::completed_tasks,
        initial_version: SeqNum,
        task_id: TaskId,
        obj_versions: Seq<(ObjId, SeqNum)>,
        ignore_prior: bool,
        ignore_next: bool,
    ) -> (res: (Seq<ObjKey>, Seq<ObjKey>))
        requires
            old(next_writer_tok).instance_id() == inst.id(),
            old(notify_state_tok).instance_id() == inst.id(),
            task_predecessors_tok.instance_id() == inst.id(),
            completed_tasks_tok.instance_id() == inst.id(),
            obj_versions.len() > 0,
            get_prior_deps::max_seq_num(obj_versions).value < u64::MAX,
        ensures
            next_writer_tok.instance_id() == old(next_writer_tok).instance_id(),
            notify_state_tok.instance_id() == old(notify_state_tok).instance_id(),
            get_prior_deps::get_prior_deps_post(
                old(next_writer_tok).value(),
                next_writer_tok.value(),
                obj_versions,
                initial_version,
                ignore_prior,
                ignore_next,
                res.0,
                res.1,
            ),
    {
        let ghost old_next_writer = next_writer_tok.value();
        let ghost state = DependencyControllerSpec {
            obj_task_map: ConcurrentMapSpec { contents: old_next_writer },
            initial_version: initial_version,
        };
        let ghost (new_state_spec, prior_keys, next_keys) =
            state.get_prior_dependency_and_update_spec(
            task_id,
            obj_versions,
            ignore_prior,
            ignore_next,
        );

        if !ignore_next {
            let next_v = get_prior_deps::next_version_spec(obj_versions);
            Self::apply_next_version_keys_for_objects_tokens_step(
                inst,
                next_writer_tok,
                notify_state_tok,
                task_id,
                obj_versions,
                next_v,
            );
        }
        get_prior_deps::lemma_get_prior_deps_satisfies_post(
            state,
            task_id,
            obj_versions,
            ignore_prior,
            ignore_next,
        );
        assert(get_prior_deps::get_prior_deps_post(
            old_next_writer,
            new_state_spec.view(),
            obj_versions,
            initial_version,
            ignore_prior,
            ignore_next,
            prior_keys,
            next_keys,
        ));

        if !ignore_next {
            let next_v = get_prior_deps::next_version_spec(obj_versions);
            assert forall|i: int|
                obj_versions[i].0.id >= 0 && 0 <= i
                    < obj_versions.len() implies next_writer_tok.value().contains_key(
                (obj_versions[i].0, next_v),
            ) by {
                assert(0 <= i < obj_versions.len());
                assert(next_writer_tok.value().contains_key((obj_versions[i].0, next_v)));
            }
        }
        assert(get_prior_deps::get_prior_deps_post(
            old_next_writer,
            next_writer_tok.value(),
            obj_versions,
            initial_version,
            ignore_prior,
            ignore_next,
            prior_keys,
            next_keys,
        ));

        (prior_keys, next_keys)
    }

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
            // from ready_to_execute_from_maps
        }
        self.complete_and_signal_step(task_id, next_keys);
    }
}

} // verus!
