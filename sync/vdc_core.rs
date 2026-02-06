// Copyright (c) Mysten Labs, Inc.
// SPDX-License-Identifier: Apache-2.0
//! Core verified VDC wrapper: struct definition, constructors, and private
//! transition wrappers.
//!
//! This module owns the `VerifiedVdcExec` type and its token-coherence
//! invariant.  The public Hoare-triple API is in `sync/hoare_api.rs`;
//! this module exposes only the pieces that other `sync/` modules need.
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
/// Fields are `pub(crate)` so that sibling modules (`hoare_api`,
/// `schedule_contract`, `refines_spec`, `harness`) can access tokens for
/// proof obligations, while external code must go through the public API.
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
    // Private transition wrappers (used by hoare_api and harnesses)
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
    // Multi-object helpers (used by hoare_api::register_objects)
    // ========================================================================
    /// Iteratively register `(obj_id, next_version)` for each object version.
    pub(crate) proof fn apply_next_version_keys_for_objects_step(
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

    /// Token-level helper: same as above but operates on bare tokens.
    /// Used by `register_objects_tokens_core`.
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
    // Executable helpers (used by hoare_api and get_prior_dependency_and_update_exec)
    // ========================================================================
    /// Executable shape: preserves ignore-flag behavior.
    /// This is the runtime-facing exec path that operates on concrete `Vec`s.
    #[verifier::exec_allows_no_decreases_clause]
    pub(crate) fn get_prior_dependency_and_update_exec(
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
