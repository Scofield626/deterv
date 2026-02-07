// Copyright (c) Mysten Labs, Inc.
// SPDX-License-Identifier: Apache-2.0
//! VDC-specific multi-object dependency registration.
//!
//! This module extends `VerifiedSyncExec` with the `register_objects`
//! operation, which bridges the VDC's `get_prior_deps` spec model to
//! the sync protocol's `register_next_key` transitions.
//!
//! ## Hoare triple
//!
//! ```text
//! { token_coherent(self)
//!   /\ obj_versions.len() > 0
//!   /\ max_seq_num(obj_versions) < u64::MAX }
//!
//!   (prior_keys, next_keys) := register_objects(task_id, obj_versions,
//!                                               ignore_prior, ignore_next)
//!
//! { token_coherent(self)
//!   /\ get_prior_deps_post(old_map, new_map, obj_versions,
//!                          initial_version, ignore_prior, ignore_next,
//!                          prior_keys, next_keys) }
//! ```
use crate::concurrent_map::ConcurrentMapSpec;
use crate::get_prior_deps::{self, DependencyControllerSpec};
use crate::sync::sync_api::VerifiedSyncExec;
use crate::sync::sync_sm;
use crate::types::*;
use vstd::map::Map;
use vstd::prelude::*;
use vstd::set::Set;

verus! {

impl VerifiedSyncExec {
    // ========================================================================
    // Token-level helpers
    // ========================================================================
    /// Iteratively register `(obj_id, next_version)` keys at the token level.
    pub(crate) proof fn apply_next_version_keys_for_objects_tokens_step(
        tracked inst: &sync_sm::SyncSM::Instance,
        tracked next_writer_tok: &mut sync_sm::SyncSM::next_writer,
        tracked notify_state_tok: &mut sync_sm::SyncSM::notify_state,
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
        tracked inst: &sync_sm::SyncSM::Instance,
        tracked next_writer_tok: &mut sync_sm::SyncSM::next_writer,
        tracked notify_state_tok: &mut sync_sm::SyncSM::notify_state,
        tracked task_predecessors_tok: &sync_sm::SyncSM::task_predecessors,
        tracked completed_tasks_tok: &sync_sm::SyncSM::completed_tasks,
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
    // register_objects — VDC-specific Hoare-triple operation
    // ========================================================================
    /// Register all object versions in the next-writer map and return
    /// prior dependency keys and next signaling keys.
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
}

} // verus!
