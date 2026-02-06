// Copyright (c) Mysten Labs, Inc.
// SPDX-License-Identifier: Apache-2.0
//! Executable-side wrapper skeleton for the VerusSync protocol.
//!
//! This module keeps a conservative executable surface while we establish the
//! transition-backed protocol and refinement bridge.
use crate::concurrent_map::ConcurrentMapSpec;
use crate::get_prior_deps::{self, DependencyControllerSpec};
use crate::sync::runtime_adapters::{TrustedMapAdapter, TrustedNotifyAdapter};
use crate::sync::vdc_sm;
use crate::types::*;
use vstd::atomic_ghost::{AtomicInvariantPredicate, AtomicU64};
use vstd::atomic_with_ghost;
use vstd::map::Map;
use vstd::prelude::*;
use vstd::set::Set;

verus! {

pub struct VerifiedVdcExec {
    pub map_rt: TrustedMapAdapter,
    pub notify_rt: TrustedNotifyAdapter,
    pub initial_version_ghost: Ghost<SeqNum>,
    pub inst: Tracked<vdc_sm::VdcSM::Instance>,
    pub next_writer_tok: Tracked<vdc_sm::VdcSM::next_writer>,
    pub notify_state_tok: Tracked<vdc_sm::VdcSM::notify_state>,
    pub task_predecessors_tok: Tracked<vdc_sm::VdcSM::task_predecessors>,
    pub completed_tasks_tok: Tracked<vdc_sm::VdcSM::completed_tasks>,
}

pub struct LinPred {}

impl AtomicInvariantPredicate<(), u64, ()> for LinPred {
    open spec fn atomic_inv(_k: (), _v: u64, _g: ()) -> bool {
        true
    }
}

/// Callback interface for business execution inside the schedule wrapper.
pub trait ScheduleExecBody {
    fn run(&mut self);
}

/// No-op execution body used by `schedule_exec_linearized`.
pub struct NoopScheduleExecBody {}

impl ScheduleExecBody for NoopScheduleExecBody {
    fn run(&mut self) {
    }
}

impl VerifiedVdcExec {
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

    /// Exec constructor mirroring `initialize_for_proof` for wrappers that need
    /// to run transition-backed methods inside executable code.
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

    pub open spec fn token_coherent(self) -> bool {
        &&& self.next_writer_tok@.instance_id() == self.inst@.id()
        &&& self.notify_state_tok@.instance_id() == self.inst@.id()
        &&& self.task_predecessors_tok@.instance_id() == self.inst@.id()
        &&& self.completed_tasks_tok@.instance_id() == self.inst@.id()
    }

    /// Wrapper-level transition step with explicit token-coherence precondition.
    pub proof fn register_next_key_step(tracked &mut self, task_id: TaskId, key: ObjKey)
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

    /// First executable linearization point using `atomic_with_ghost!`.
    ///
    /// This currently uses a local linearization marker atomic; it can be
    /// swapped for real runtime atomic/map boundaries as adapters mature.
    pub fn register_next_key_linearized(&mut self, task_id: TaskId, key: ObjKey)
        requires
            old(self).token_coherent(),
        ensures
            self.token_coherent(),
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
        let _owner = self.map_rt.entry_or_insert_exec(key, task_id);
        self.notify_rt.register_exec(key);

        let lin = AtomicU64::<(), (), LinPred>::new(Ghost(()), 0, Tracked(()));
        let _ =
            atomic_with_ghost!(
            &lin => load();
            ghost g =>
        {
            self.inst.borrow().register_next_key(
                task_id,
                key,
                self.next_writer_tok.borrow_mut(),
                self.notify_state_tok.borrow_mut(),
            );
        });
    }

    /// Helper: insert `(obj_id, next_version)` for each object version.
    pub proof fn apply_next_version_keys_for_objects_step(
        tracked &mut self,
        task_id: TaskId,
        obj_versions: Seq<(ObjId, SeqNum)>,
        next_version: SeqNum,
    )
        requires
            old(self).token_coherent(),
        ensures
            self.token_coherent(),
            self.task_predecessors_tok@.value() == old(self).task_predecessors_tok@.value(),
            self.completed_tasks_tok@.value() == old(self).completed_tasks_tok@.value(),
            self.initial_version_ghost@ == old(self).initial_version_ghost@,
            forall|k: ObjKey|
                old(self).next_writer_tok@.value().contains_key(k)
                    ==> self.next_writer_tok@.value().contains_key(k),
            forall|i: int|
                0 <= i < obj_versions.len() ==> self.next_writer_tok@.value().contains_key(
                    (obj_versions[i].0, next_version),
                ),
        decreases obj_versions.len(),
    {
        if obj_versions.len() == 0 {
        } else {
            let ghost entry_next_writer = self.next_writer_tok@.value();
            let key = (obj_versions[0].0, next_version);
            self.register_next_key_step(task_id, key);

            let ghost after_register_next_writer = self.next_writer_tok@.value();
            let rest = obj_versions.drop_first();
            self.apply_next_version_keys_for_objects_step(task_id, rest, next_version);

            assert forall|i: int|
                0 <= i < obj_versions.len() implies self.next_writer_tok@.value().contains_key(
                (obj_versions[i].0, next_version),
            ) by {
                if i == 0 {
                    assert(obj_versions[i].0 == obj_versions[0].0);
                    assert(after_register_next_writer.contains_key(key));
                    assert(self.next_writer_tok@.value().contains_key(key));
                } else {
                    assert(0 <= i - 1 < rest.len());
                    assert(obj_versions[i] == rest[i - 1]);
                    assert(self.next_writer_tok@.value().contains_key(
                        (rest[i - 1].0, next_version),
                    ));
                }
            }

            assert forall|k: ObjKey|
                entry_next_writer.contains_key(
                    k,
                ) implies self.next_writer_tok@.value().contains_key(k) by {
                assert(after_register_next_writer.contains_key(k));
                assert(self.next_writer_tok@.value().contains_key(k));
            }
        }
    }

    /// Token-level helper usable from both proof and linearized exec wrappers.
    proof fn apply_next_version_keys_for_objects_tokens_step(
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

    /// Token-level proof slice with full `get_prior_deps_post` guarantee.
    proof fn get_prior_dependency_and_update_tokens_core(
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

    /// Transition-backed proof slice:
    /// compute prior/next keys by existing spec model and apply next-key inserts
    /// through transition-backed wrapper steps.
    pub proof fn get_prior_dependency_and_update_tokens_step(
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
        Self::get_prior_dependency_and_update_tokens_core(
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

    /// Linearized wrapper for `get_prior_dependency_and_update`.
    ///
    /// Runtime-side map/notify operations are still adapter stubs; this method
    /// establishes the linearization point and carries the verified postcondition.
    pub fn get_prior_dependency_and_update_linearized(
        &mut self,
        task_id: TaskId,
        obj_versions: Ghost<Seq<(ObjId, SeqNum)>>,
        ignore_prior: bool,
        ignore_next: bool,
    ) -> (res: Ghost<(Seq<ObjKey>, Seq<ObjKey>)>)
        requires
            old(self).token_coherent(),
            obj_versions@.len() > 0,
            get_prior_deps::max_seq_num(obj_versions@).value < u64::MAX,
        ensures
            self.token_coherent(),
            self.task_predecessors_tok@.value() == old(self).task_predecessors_tok@.value(),
            self.completed_tasks_tok@.value() == old(self).completed_tasks_tok@.value(),
            self.initial_version_ghost@ == old(self).initial_version_ghost@,
            get_prior_deps::get_prior_deps_post(
                old(self).next_writer_tok@.value(),
                self.next_writer_tok@.value(),
                obj_versions@,
                old(self).initial_version_ghost@,
                ignore_prior,
                ignore_next,
                res@.0,
                res@.1,
            ),
    {
        let ghost mut out = (Seq::<ObjKey>::empty(), Seq::<ObjKey>::empty());
        let lin = AtomicU64::<(), (), LinPred>::new(Ghost(()), 0, Tracked(()));
        let _ =
            atomic_with_ghost!(
            &lin => load();
            ghost g =>
        {
            let (prior_keys, next_keys) = Self::get_prior_dependency_and_update_tokens_core(
                self.inst.borrow(),
                self.next_writer_tok.borrow_mut(),
                self.notify_state_tok.borrow_mut(),
                self.task_predecessors_tok.borrow(),
                self.completed_tasks_tok.borrow(),
                self.initial_version_ghost@,
                task_id,
                obj_versions@,
                ignore_prior,
                ignore_next,
            );
            out = (prior_keys, next_keys);
        });
        Ghost(out)
    }

    /// Linearized wrapper for dependency registration.
    pub fn register_task_deps_linearized(&mut self, task_id: TaskId, deps: Ghost<Set<ObjKey>>)
        requires
            old(self).token_coherent(),
            !old(self).task_predecessors_tok@.value().contains_key(task_id),
            forall|k: ObjKey|
                deps@.contains(k) ==> old(self).notify_state_tok@.value().contains_key(k),
        ensures
            self.token_coherent(),
            self.task_predecessors_tok@.value().contains_key(task_id),
            self.task_predecessors_tok@.value()[task_id] == deps@,
            self.notify_state_tok@.value() == old(self).notify_state_tok@.value(),
            self.completed_tasks_tok@.value() == old(self).completed_tasks_tok@.value(),
    {
        let lin = AtomicU64::<(), (), LinPred>::new(Ghost(()), 0, Tracked(()));
        let _ =
            atomic_with_ghost!(
            &lin => load();
            ghost g =>
        {
            self.inst.borrow().register_task_deps(
                task_id,
                deps@,
                self.notify_state_tok.borrow(),
                self.task_predecessors_tok.borrow_mut(),
            );
        });
    }

    /// Linearized wrapper for task completion and signaling.
    pub fn complete_and_signal_linearized(&mut self, task_id: TaskId, next_keys: Ghost<Set<ObjKey>>)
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
                next_keys@.contains(k) ==> old(self).notify_state_tok@.value().contains_key(k),
        ensures
            self.token_coherent(),
            self.task_predecessors_tok@.value() == old(self).task_predecessors_tok@.value(),
            self.completed_tasks_tok@.value() == old(self).completed_tasks_tok@.value().insert(
                task_id,
            ),
            self.completed_tasks_tok@.value().contains(task_id),
            forall|k: ObjKey|
                next_keys@.contains(k) ==> self.notify_state_tok@.value().contains_key(k)
                    && self.notify_state_tok@.value()[k] == NotifyState::Signaled,
    {
        let lin = AtomicU64::<(), (), LinPred>::new(Ghost(()), 0, Tracked(()));
        let _ =
            atomic_with_ghost!(
            &lin => load();
            ghost g =>
        {
            self.inst.borrow().complete_and_signal(
                task_id,
                next_keys@,
                self.notify_state_tok.borrow_mut(),
                self.task_predecessors_tok.borrow(),
                self.completed_tasks_tok.borrow_mut(),
            );
        });
    }

    /// Linearized scheduler API: register predecessor dependencies for `task_id`.
    ///
    /// This is the runtime-facing prepare step before readiness/await handling.
    pub fn schedule_prepare_linearized(&mut self, task_id: TaskId, deps: Ghost<Set<ObjKey>>)
        requires
            old(self).token_coherent(),
            !old(self).task_predecessors_tok@.value().contains_key(task_id),
            forall|k: ObjKey|
                deps@.contains(k) ==> old(self).notify_state_tok@.value().contains_key(k),
        ensures
            self.token_coherent(),
            self.task_predecessors_tok@.value().contains_key(task_id),
            self.task_predecessors_tok@.value()[task_id] == deps@,
            self.notify_state_tok@.value() == old(self).notify_state_tok@.value(),
            self.completed_tasks_tok@.value() == old(self).completed_tasks_tok@.value(),
    {
        self.register_task_deps_linearized(task_id, deps);
    }

    /// Linearized scheduler API: explicit await boundary for registered
    /// predecessor dependencies.
    pub fn schedule_await_ready_linearized(&mut self, task_id: TaskId)
        requires
            old(self).token_coherent(),
            old(self).task_predecessors_tok@.value().contains_key(task_id),
            forall|k: ObjKey|
                old(self).task_predecessors_tok@.value()[task_id].contains(k) ==> old(
                    self,
                ).notify_state_tok@.value().contains_key(k) && old(
                    self,
                ).notify_state_tok@.value()[k] == NotifyState::Signaled,
        ensures
            self.token_coherent(),
            self.next_writer_tok@.value() == old(self).next_writer_tok@.value(),
            self.notify_state_tok@.value() == old(self).notify_state_tok@.value(),
            self.task_predecessors_tok@.value() == old(self).task_predecessors_tok@.value(),
            self.completed_tasks_tok@.value() == old(self).completed_tasks_tok@.value(),
    {
        let ghost deps = self.task_predecessors_tok@.value()[task_id];
        self.notify_rt.await_set_exec(Ghost(deps));
    }

    /// Linearized scheduler API: run completion/signaling once dependency
    /// readiness has been established by the caller.
    pub fn schedule_exec_when_ready_linearized(
        &mut self,
        task_id: TaskId,
        next_keys: Ghost<Set<ObjKey>>,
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
                next_keys@.contains(k) ==> old(self).notify_state_tok@.value().contains_key(k),
        ensures
            self.token_coherent(),
            self.task_predecessors_tok@.value() == old(self).task_predecessors_tok@.value(),
            self.completed_tasks_tok@.value() == old(self).completed_tasks_tok@.value().insert(
                task_id,
            ),
            self.completed_tasks_tok@.value().contains(task_id),
            forall|k: ObjKey|
                next_keys@.contains(k) ==> self.notify_state_tok@.value().contains_key(k)
                    && self.notify_state_tok@.value()[k] == NotifyState::Signaled,
    {
        self.complete_and_signal_linearized(task_id, next_keys);
    }

    /// Linearized schedule API with explicit execution callback.
    ///
    /// Call shape:
    /// `register deps -> await deps -> exec body -> complete+signal`.
    pub fn schedule_exec_with_body_linearized(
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
        let ghost notify_before = self.notify_state_tok@.value();
        self.schedule_prepare_linearized(task_id, deps);
        proof {
            assert(self.notify_state_tok@.value() == notify_before);
            assert forall|k: ObjKey|
                self.task_predecessors_tok@.value()[task_id].contains(
                    k,
                ) implies self.notify_state_tok@.value().contains_key(k)
                && self.notify_state_tok@.value()[k] == NotifyState::Signaled by {
                assert(self.task_predecessors_tok@.value()[task_id].contains(k));
                assert(self.task_predecessors_tok@.value()[task_id] == deps@);
                assert(deps@.contains(k));
            }
            assert forall|k: ObjKey|
                next_keys@.contains(k) implies self.notify_state_tok@.value().contains_key(k) by {
                assert(notify_before.contains_key(k));
            }
        }
        self.schedule_await_ready_linearized(task_id);
        exec_body.run();
        self.schedule_exec_when_ready_linearized(task_id, next_keys);
    }

    /// Linearized end-to-end scheduling API:
    /// register deps, execute under readiness precondition, then notify next deps.
    ///
    /// This provides the standalone call-shape expected by runtime call sites.
    pub fn schedule_exec_linearized(
        &mut self,
        task_id: TaskId,
        deps: Ghost<Set<ObjKey>>,
        next_keys: Ghost<Set<ObjKey>>,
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
        let mut no_op_body = NoopScheduleExecBody {  };
        self.schedule_exec_with_body_linearized(task_id, deps, next_keys, &mut no_op_body);
    }

    pub proof fn register_task_deps_step(tracked &mut self, task_id: TaskId, deps: Set<ObjKey>)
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

    pub proof fn complete_and_signal_step(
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

    /// Executable shape: preserves ignore-flag behavior while we build
    /// transition-backed `atomic_with_ghost!` linearization points.
    #[verifier::exec_allows_no_decreases_clause]
    pub fn get_prior_dependency_and_update_exec(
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
        let mut prior: Vec<ObjKey> = Vec::new();
        let mut next: Vec<ObjKey> = Vec::new();

        proof {
            get_prior_deps::lemma_max_is_upper_bound(obj_versions@);
            assert forall|j: int| 0 <= j < obj_versions@.len() implies obj_versions@[j].1.value
                < u64::MAX by {
                assert(get_prior_deps::max_seq_num(obj_versions@).value
                    >= obj_versions@[j].1.value);
                assert(get_prior_deps::max_seq_num(obj_versions@).value < u64::MAX);
            }
            assert(0 <= 0 < obj_versions@.len());
            assert(obj_versions@[0].1.value < u64::MAX);
        }

        let mut max_value = obj_versions[0].1.value;
        let mut i: usize = 1;
        while i < obj_versions.len()
            invariant
                i <= obj_versions.len(),
                max_value < u64::MAX,
                forall|j: int| 0 <= j < obj_versions@.len() ==> obj_versions@[j].1.value < u64::MAX,
        {
            let curr = obj_versions[i].1.value;
            if curr > max_value {
                if curr < u64::MAX {
                    max_value = curr;
                }
            }
            assert(max_value < u64::MAX);
            i = i + 1;
        }
        let next_version = SeqNum { value: max_value + 1 };

        if !ignore_prior {
            let mut j: usize = 0;
            while j < obj_versions.len()
                invariant
                    j <= obj_versions.len(),
            {
                let obj_id = obj_versions[j].0;
                let seq_num = obj_versions[j].1;
                let key = (obj_id, seq_num);
                if seq_num.value > INITIAL_VERSION && self.map_rt.contains_exec(key) {
                    prior.push(key);
                }
                j = j + 1;
            }
        }
        if !ignore_next {
            let mut k: usize = 0;
            while k < obj_versions.len()
                invariant
                    k <= obj_versions.len(),
            {
                let obj_id = obj_versions[k].0;
                let key = (obj_id, next_version);
                let _owner = self.map_rt.entry_or_insert_exec(key, task_id);
                self.notify_rt.register_exec(key);
                next.push(key);
                k = k + 1;
            }
        }
        if ignore_prior {
            assert(prior@.len() == 0);
        }
        if ignore_next {
            assert(next@.len() == 0);
        }
        (prior, next)
    }
}

} // verus!
