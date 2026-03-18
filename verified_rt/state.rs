// Copyright (c) Mysten Labs, Inc.
// SPDX-License-Identifier: Apache-2.0
#![deny(unsafe_code)]
use super::signal_facts::{
    signal_fact_advance_head, signal_fact_ctx_sound, signal_fact_ctx_tracks, signal_fact_init,
    signal_fact_record_committed_obj_versions, SignalFactCtx,
};
use super::vdc::{
    first_occurrence_map, lemma_registered_view_after_written_obj,
    lemma_task_spec_entry_matches_first_occurrence, obj_versions_match_registered_view,
    obj_versions_write_set, registered_version_from_view,
    registered_view_after_verified_rt_registration, task_spec_well_formed, TrustedVdc,
    TrustedVdcState,
};
use crate::framework::boundary::{advance_head, head_version};
use crate::framework::concurrent_ghost::{init_obj_invariant, ObjInvariant, WriteFrag};
use crate::framework::ghost_state::DepState;
use crate::framework::types::*;
use vstd::map::{group_map_axioms, Map};
use vstd::map_lib::*;
use vstd::prelude::*;
use vstd::set::{group_set_axioms, Set};

verus! {

/// Unified tracked ghost state for the verified runtime.
pub tracked struct VerifiedRtState {
    pub ghost registered: Map<ObjId, SeqNum>,
    pub ghost allocated_task_ids: Set<TaskId>,
    pub ghost head: Map<ObjId, SeqNum>,
    pub ghost completed_tasks: Set<TaskId>,
    pub tracked ctx: SignalFactCtx,
}

impl VerifiedRtState {
    pub open spec fn ghost_inv(self) -> bool {
        &&& self.ctx.head_tok.instance_id() == self.ctx.inst.id()
        &&& forall|key: (ObjId, SeqNum)|
            self.ctx.committed_keys.contains(key) ==> self.ctx.head_tok.value().contains_key(key.0)
                && self.ctx.head_tok.value()[key.0].value >= key.1.value
        &&& self.ctx.head_tok.value() == self.head
        &&& forall|obj: ObjId|
            self.registered.contains_key(obj) && self.head.contains_key(obj)
                ==> self.registered[obj].value >= self.head[obj].value
        &&& forall|obj: ObjId|
            self.head.contains_key(obj) && !self.registered.contains_key(obj)
                ==> self.head[obj].value == INITIAL_VERSION
        &&& forall|obj: ObjId, ver: SeqNum|
            self.head.contains_key(obj) && ver.value > INITIAL_VERSION && ver.value
                <= self.head[obj].value ==> self.ctx.committed_keys.contains((obj, ver))
    }

    pub open spec fn inv(self, vdc: &TrustedVdc) -> bool {
        &&& vdc.well_formed()
        &&& vdc.registered_view() == self.registered
        &&& vdc.allocated_task_ids() == self.allocated_task_ids
        &&& self.ghost_inv()
    }

    pub(crate) proof fn advance_for_spawn(
        tracked &mut self,
        vdc: &TrustedVdc,
        task_id: TaskId,
        obj_versions: Seq<(ObjId, SeqNum)>,
    )
        requires
            old(self).ghost_inv(),
            old(self).allocated_task_ids.contains(task_id),
            !old(self).completed_tasks.contains(task_id),
            task_spec_well_formed(obj_versions),
            vdc.well_formed(),
            forall|obj: ObjId|
                obj_versions_write_set(obj_versions).contains(obj) ==> registered_version_from_view(
                    old(self).registered,
                    obj,
                ).value < u64::MAX,
            registered_view_after_verified_rt_registration(
                old(self).registered,
                vdc.registered_view(),
                obj_versions,
            ),
            vdc.allocated_task_ids() == old(self).allocated_task_ids,
            obj_versions_match_registered_view(old(self).registered, obj_versions),
            forall|obj: ObjId|
                obj_versions_write_set(obj_versions).contains(obj) ==> old(self).head.contains_key(
                    obj,
                ) && old(self).head[obj].value >= first_occurrence_map(obj_versions)[obj].value,
        ensures
            self.inv(vdc),
            self.allocated_task_ids == old(self).allocated_task_ids,
            registered_view_after_verified_rt_registration(
                old(self).registered,
                self.registered,
                obj_versions,
            ),
            self.head == advance_head(old(self).head, obj_versions_write_set(obj_versions)),
            self.completed_tasks == old(self).completed_tasks.insert(task_id),
    {
        let ghost old_state = *self;
        let ghost writes = obj_versions_write_set(obj_versions);
        let ghost dep_before = DepState {
            head: old_state.head,
            completed_tasks: old_state.completed_tasks,
        };
        let ghost dep_after = DepState {
            head: advance_head(old_state.head, writes),
            completed_tasks: old_state.completed_tasks.insert(task_id),
        };

        assert(signal_fact_ctx_tracks(old_state.ctx, dep_before)) by {
            assert(signal_fact_ctx_sound(old_state.ctx)) by {
                assert(old_state.ctx.head_tok.instance_id() == old_state.ctx.inst.id());
                assert forall|key: (ObjId, SeqNum)|
                    old_state.ctx.committed_keys.contains(
                        key,
                    ) implies old_state.ctx.head_tok.value().contains_key(key.0)
                    && old_state.ctx.head_tok.value()[key.0].value >= key.1.value by {}
            }
            assert(old_state.ctx.head_tok.value() == dep_before.head);
        }

        assert forall|obj: ObjId|
            writes.contains(obj) && dep_before.head.contains_key(
                obj,
            ) implies dep_before.head[obj].value < u64::MAX by {
            if old_state.registered.contains_key(obj) {
                assert(old_state.registered[obj].value >= dep_before.head[obj].value);
                assert(old_state.registered[obj].value < u64::MAX);
            } else {
                assert(dep_before.head[obj].value == INITIAL_VERSION);
            }
        }

        signal_fact_advance_head(&mut self.ctx, writes, dep_before, &dep_after);

        assert forall|obj: ObjId| writes.contains(obj) implies first_occurrence_map(
            obj_versions,
        )[obj] == head_version(old_state.head, obj) by {
            let ver = first_occurrence_map(obj_versions)[obj];
            assert(obj_versions_match_registered_view(old_state.registered, obj_versions));
            assert(ver == registered_version_from_view(old_state.registered, obj));
            assert(old_state.head.contains_key(obj));
            if old_state.registered.contains_key(obj) {
                assert(old_state.registered[obj].value >= old_state.head[obj].value);
                assert(old_state.head[obj].value >= ver.value);
                assert(old_state.registered[obj].value == ver.value);
                assert(old_state.head[obj].value == ver.value);
            } else {
                assert(ver.value == INITIAL_VERSION);
                assert(old_state.head[obj].value >= INITIAL_VERSION);
                assert(old_state.head[obj].value == INITIAL_VERSION);
            }
            assert(head_version(old_state.head, obj) == old_state.head[obj]);
        }

        assert forall|i: int|
            0 <= i < obj_versions.len() implies self.ctx.head_tok.value().contains_key(
            obj_versions[i].0,
        ) && self.ctx.head_tok.value()[obj_versions[i].0].value
            >= obj_versions[i].1.next_spec().value by {
            let obj = obj_versions[i].0;
            lemma_task_spec_entry_matches_first_occurrence(obj_versions, i);
            assert(writes.contains(obj)) by {
                assert(0 <= i < obj_versions.len());
                assert(obj_versions[i].0 == obj);
            }
            assert(first_occurrence_map(obj_versions)[obj] == obj_versions[i].1);
            assert(dep_after.head.contains_key(obj));
            assert(dep_after.head[obj] == head_version(old_state.head, obj).next_spec());
            assert(self.ctx.head_tok.value() == dep_after.head);
        }

        signal_fact_record_committed_obj_versions(&mut self.ctx, obj_versions, 0);

        self.registered = vdc.registered_view();
        self.allocated_task_ids = vdc.allocated_task_ids();
        self.head = dep_after.head;
        self.completed_tasks = dep_after.completed_tasks;

        assert(self.registered == vdc.registered_view());
        assert forall|obj: ObjId| writes.contains(obj) implies self.registered.contains_key(obj)
            && self.registered[obj] == registered_version_from_view(
            old_state.registered,
            obj,
        ).next_spec() by {
            if writes.contains(obj) {
                assert(obj_versions_write_set(obj_versions).contains(obj));
                lemma_registered_view_after_written_obj(
                    old_state.registered,
                    vdc.registered_view(),
                    obj_versions,
                    obj,
                );
                assert(vdc.registered_view().contains_key(obj));
                assert(vdc.registered_view()[obj] == registered_version_from_view(
                    old_state.registered,
                    obj,
                ).next_spec());
                assert(self.registered.contains_key(obj));
                assert(self.registered[obj] == vdc.registered_view()[obj]);
            }
        }

        assert(self.ghost_inv()) by {
            assert(signal_fact_ctx_sound(self.ctx));
            assert(self.ctx.head_tok.instance_id() == self.ctx.inst.id());
            assert forall|key: (ObjId, SeqNum)|
                self.ctx.committed_keys.contains(
                    key,
                ) implies self.ctx.head_tok.value().contains_key(key.0)
                && self.ctx.head_tok.value()[key.0].value >= key.1.value by {}
            assert(self.ctx.head_tok.value() == self.head);

            assert forall|obj: ObjId|
                self.registered.contains_key(obj) && self.head.contains_key(
                    obj,
                ) implies self.registered[obj].value >= self.head[obj].value by {
                if writes.contains(obj) {
                    assert(self.registered[obj] == registered_version_from_view(
                        old_state.registered,
                        obj,
                    ).next_spec());
                    assert(self.head[obj] == head_version(old_state.head, obj).next_spec());
                    assert(registered_version_from_view(old_state.registered, obj) == head_version(
                        old_state.head,
                        obj,
                    ));
                } else if old_state.registered.contains_key(obj) {
                    assert(self.registered[obj] == old_state.registered[obj]);
                    assert(self.head[obj] == old_state.head[obj]);
                    assert(old_state.registered[obj].value >= old_state.head[obj].value);
                } else {
                    assert(self.head[obj] == old_state.head[obj]);
                    assert(old_state.head[obj].value == INITIAL_VERSION);
                    assert(self.registered[obj].value >= INITIAL_VERSION);
                }
            }

            assert forall|obj: ObjId|
                self.head.contains_key(obj) && !self.registered.contains_key(
                    obj,
                ) implies self.head[obj].value == INITIAL_VERSION by {
                if writes.contains(obj) {
                    assert(self.registered.contains_key(obj));
                } else {
                    assert(self.head[obj] == old_state.head[obj]);
                    if old_state.registered.contains_key(obj) {
                        assert(self.registered.contains_key(obj));
                    } else {
                        assert(old_state.head[obj].value == INITIAL_VERSION);
                    }
                }
            }

            assert forall|obj: ObjId, ver: SeqNum|
                self.head.contains_key(obj) && ver.value > INITIAL_VERSION && ver.value
                    <= self.head[obj].value implies self.ctx.committed_keys.contains(
                (obj, ver),
            ) by {
                if writes.contains(obj) {
                    if old_state.head.contains_key(obj) && ver.value <= old_state.head[obj].value {
                        assert(old_state.ctx.committed_keys.contains((obj, ver)));
                    } else {
                        let i = choose|i: int|
                            0 <= i < obj_versions.len() && obj_versions[i].0 == obj;
                        lemma_task_spec_entry_matches_first_occurrence(obj_versions, i);
                        assert(obj_versions[i].1 == first_occurrence_map(obj_versions)[obj]);
                        assert(self.ctx.committed_keys.contains(
                            (obj_versions[i].0, obj_versions[i].1.next_spec()),
                        ));
                        assert(ver == obj_versions[i].1.next_spec());
                    }
                } else {
                    assert(old_state.head.contains_key(obj));
                    assert(self.head[obj] == old_state.head[obj]);
                    assert(old_state.ctx.committed_keys.contains((obj, ver)));
                }
            }
        }

        assert(self.inv(vdc));
    }
}

/// Per-object concurrent commit state paired with the verified runtime.
///
/// `invariants` are shared and never consumed. `frag_pool` carries the
/// coordinator-owned fragments that are still available at spawn time.
pub tracked struct ConcurrentRtState {
    pub ghost invariants: Map<ObjId, ObjInvariant>,
    pub tracked frag_pool: Map<ObjId, WriteFrag>,
}

impl ConcurrentRtState {
    pub open spec fn wf(self) -> bool {
        &&& forall|obj: ObjId|
            self.invariants.contains_key(obj) ==> self.invariants[obj].constant().0 == obj
        &&& self.frag_pool.dom().subset_of(self.invariants.dom())
        &&& forall|obj: ObjId|
            self.frag_pool.contains_key(obj) ==> self.invariants.contains_key(obj)
                && self.invariants[obj].constant().0 == obj && self.invariants[obj].constant().1
                == self.frag_pool[obj].auth_id && self.frag_pool[obj].obj == obj
                && self.frag_pool[obj].version().value == INITIAL_VERSION
                && self.frag_pool[obj].wf()
    }
}

proof fn init_concurrent_state_rec(init_head: Map<ObjId, SeqNum>) -> (tracked state:
    ConcurrentRtState)
    requires
        init_head.dom().finite(),
        forall|obj: ObjId| init_head.contains_key(obj) ==> init_head[obj].value == INITIAL_VERSION,
    ensures
        state.wf(),
        state.invariants.dom() == init_head.dom(),
        state.frag_pool.dom() == init_head.dom(),
        forall|obj: ObjId|
            init_head.contains_key(obj) ==> state.invariants.contains_key(obj)
                && state.frag_pool.contains_key(obj) && state.invariants[obj].constant().0 == obj
                && state.invariants[obj].constant().1 == state.frag_pool[obj].auth_id
                && state.frag_pool[obj].obj == obj && state.frag_pool[obj].version()
                == init_head[obj] && state.frag_pool[obj].wf(),
    decreases init_head.len(),
{
    if init_head.len() == 0 {
        let tracked frag_pool = Map::<ObjId, WriteFrag>::tracked_empty();
        let tracked state = ConcurrentRtState { invariants: Map::empty(), frag_pool };
        broadcast use group_map_axioms;

        assert(state.invariants.dom() == init_head.dom());
        assert(state.frag_pool.dom() == init_head.dom());
        assert(state.wf()) by {
            assert forall|obj: ObjId|
                state.invariants.contains_key(obj) implies state.invariants[obj].constant().0
                == obj by {}
            assert forall|obj: ObjId|
                state.frag_pool.contains_key(obj) implies state.invariants.contains_key(obj)
                && state.invariants[obj].constant().0 == obj && state.invariants[obj].constant().1
                == state.frag_pool[obj].auth_id && state.frag_pool[obj].obj == obj
                && state.frag_pool[obj].wf() by {}
        }
        assert forall|obj: ObjId| init_head.contains_key(obj) implies state.invariants.contains_key(
            obj,
        ) && state.frag_pool.contains_key(obj) && state.invariants[obj].constant().0 == obj
            && state.invariants[obj].constant().1 == state.frag_pool[obj].auth_id
            && state.frag_pool[obj].obj == obj && state.frag_pool[obj].version() == init_head[obj]
            && state.frag_pool[obj].wf() by {}
        state
    } else {
        broadcast use group_map_axioms;
        broadcast use group_set_axioms;

        let obj = init_head.dom().choose();
        assert(init_head.contains_key(obj));
        let version = init_head[obj];
        assert(version.value == INITIAL_VERSION);
        let rest = init_head.remove(obj);
        init_head.lemma_remove_key_len(obj);
        assert(rest.len() < init_head.len());
        let tracked mut state = init_concurrent_state_rec(rest);
        let ghost rest_invariants = state.invariants;
        let ghost rest_frag_pool = state.frag_pool;
        let tracked (inv, frag) = init_obj_invariant(obj, version, obj.id as int);
        let ghost invariants = state.invariants.insert(obj, inv);
        state.frag_pool.tracked_insert(obj, frag);
        assert(rest.contains_key(obj) == false);
        assert(invariants.dom() == init_head.dom());
        assert(state.frag_pool.dom() == init_head.dom());
        let tracked state = ConcurrentRtState { invariants, frag_pool: state.frag_pool };
        assert(state.wf()) by {
            assert forall|inv_obj: ObjId|
                state.invariants.contains_key(
                    inv_obj,
                ) implies state.invariants[inv_obj].constant().0 == inv_obj by {
                if inv_obj == obj {
                    assert(state.invariants[inv_obj] == inv);
                } else {
                    assert(rest_invariants.contains_key(inv_obj));
                    assert(state.invariants[inv_obj] == rest_invariants[inv_obj]);
                    assert(rest_invariants[inv_obj].constant().0 == inv_obj);
                }
            }
            assert forall|pool_obj: ObjId|
                state.frag_pool.contains_key(pool_obj) implies state.invariants.contains_key(
                pool_obj,
            ) && state.invariants[pool_obj].constant().0 == pool_obj
                && state.invariants[pool_obj].constant().1 == state.frag_pool[pool_obj].auth_id
                && state.frag_pool[pool_obj].obj == pool_obj && state.frag_pool[pool_obj].wf() by {
                if pool_obj == obj {
                    assert(state.frag_pool[pool_obj] == frag);
                    assert(state.invariants[pool_obj] == inv);
                } else {
                    assert(rest_frag_pool.contains_key(pool_obj));
                    assert(state.frag_pool[pool_obj] == rest_frag_pool[pool_obj]);
                    assert(rest_invariants.contains_key(pool_obj));
                    assert(state.invariants[pool_obj] == rest_invariants[pool_obj]);
                }
            }
        }
        assert forall|head_obj: ObjId|
            init_head.contains_key(head_obj) implies state.invariants.contains_key(head_obj)
            && state.frag_pool.contains_key(head_obj) && state.invariants[head_obj].constant().0
            == head_obj && state.invariants[head_obj].constant().1
            == state.frag_pool[head_obj].auth_id && state.frag_pool[head_obj].obj == head_obj
            && state.frag_pool[head_obj].version() == init_head[head_obj]
            && state.frag_pool[head_obj].wf() by {
            if head_obj == obj {
                assert(state.invariants[head_obj] == inv);
                assert(state.frag_pool[head_obj] == frag);
                assert(version == init_head[head_obj]);
            } else {
                assert(rest.contains_key(head_obj));
                assert(state.invariants[head_obj] == rest_invariants[head_obj]);
                assert(state.frag_pool[head_obj] == rest_frag_pool[head_obj]);
                assert(rest[head_obj] == init_head[head_obj]);
            }
        }
        state
    }
}

impl TrustedVdc {
    /// Build the initial unified tracked runtime state for a fresh controller.
    ///
    /// `init_head` names the objects initially available at `INITIAL_VERSION`.
    pub proof fn init_rt_state(&self, init_head: Map<ObjId, SeqNum>) -> (tracked state:
        VerifiedRtState)
        requires
            self.registered_view() == Map::<ObjId, SeqNum>::empty(),
            self.allocated_task_ids() == Set::<TaskId>::empty(),
            self.well_formed(),
            forall|obj: ObjId|
                init_head.contains_key(obj) ==> init_head[obj].value == INITIAL_VERSION,
        ensures
            state.inv(self),
            state.registered == Map::<ObjId, SeqNum>::empty(),
            state.allocated_task_ids == Set::<TaskId>::empty(),
            state.head == init_head,
            state.completed_tasks == Set::<TaskId>::empty(),
    {
        let tracked dep_state = DepState { head: init_head, completed_tasks: Set::empty() };
        let tracked ctx = signal_fact_init(&dep_state);
        let tracked state = VerifiedRtState {
            registered: Map::empty(),
            allocated_task_ids: Set::empty(),
            head: init_head,
            completed_tasks: Set::empty(),
            ctx,
        };
        assert(state.inv(self)) by {
            assert(signal_fact_ctx_sound(state.ctx));
            assert(state.ctx.head_tok.value() == state.head);
            assert forall|obj: ObjId|
                state.registered.contains_key(obj) && state.head.contains_key(
                    obj,
                ) implies state.registered[obj].value >= state.head[obj].value by {}
            assert forall|obj: ObjId|
                state.head.contains_key(obj) && !state.registered.contains_key(
                    obj,
                ) implies state.head[obj].value == INITIAL_VERSION by {
                assert(init_head[obj].value == INITIAL_VERSION);
            }
            assert forall|obj: ObjId, ver: SeqNum|
                state.head.contains_key(obj) && ver.value > INITIAL_VERSION && ver.value
                    <= state.head[obj].value implies state.ctx.committed_keys.contains(
                (obj, ver),
            ) by {
                assert(init_head[obj].value == INITIAL_VERSION);
                assert(!(ver.value > INITIAL_VERSION && ver.value <= INITIAL_VERSION));
            }
        }
        state
    }

    /// Build the concurrent companion state for per-object fragment commits.
    pub proof fn init_concurrent_state(&self, init_head: Map<ObjId, SeqNum>) -> (tracked state:
        ConcurrentRtState)
        requires
            self.well_formed(),
            init_head.dom().finite(),
            forall|obj: ObjId|
                init_head.contains_key(obj) ==> init_head[obj].value == INITIAL_VERSION,
        ensures
            state.wf(),
            state.invariants.dom() == init_head.dom(),
            state.frag_pool.dom() == init_head.dom(),
            forall|obj: ObjId|
                init_head.contains_key(obj) ==> state.invariants.contains_key(obj)
                    && state.frag_pool.contains_key(obj) && state.invariants[obj].constant().0
                    == obj && state.invariants[obj].constant().1 == state.frag_pool[obj].auth_id
                    && state.frag_pool[obj].obj == obj && state.frag_pool[obj].version()
                    == init_head[obj] && state.frag_pool[obj].wf(),
    {
        init_concurrent_state_rec(init_head)
    }

    /// Allocate a task ID while updating the unified runtime state.
    pub fn next_task_id_with_rt_state(
        &self,
        Tracked(rt_state): Tracked<&mut VerifiedRtState>,
    ) -> (id: u64)
        requires
            old(rt_state).inv(self),
        ensures
            rt_state.inv(self),
            rt_state.registered == old(rt_state).registered,
            rt_state.head == old(rt_state).head,
            rt_state.completed_tasks == old(rt_state).completed_tasks,
            rt_state.allocated_task_ids == old(rt_state).allocated_task_ids.insert(id),
            !old(rt_state).allocated_task_ids.contains(id),
    {
        let tracked mut vdc_state = TrustedVdcState {
            registered: old(rt_state).registered,
            allocated_task_ids: old(rt_state).allocated_task_ids,
        };
        let id = self.next_task_id_with_state(Tracked(&mut vdc_state));
        proof {
            rt_state.registered = vdc_state.registered;
            rt_state.allocated_task_ids = vdc_state.allocated_task_ids;
            assert(rt_state.inv(self)) by {
                assert(signal_fact_ctx_sound(rt_state.ctx));
                assert(rt_state.ctx.head_tok.value() == rt_state.head);
                assert forall|obj: ObjId|
                    rt_state.registered.contains_key(obj) && rt_state.head.contains_key(
                        obj,
                    ) implies rt_state.registered[obj].value >= rt_state.head[obj].value by {
                    assert(old(rt_state).registered.contains_key(obj));
                    assert(rt_state.registered[obj] == old(rt_state).registered[obj]);
                    assert(old(rt_state).registered[obj].value >= old(rt_state).head[obj].value);
                    assert(rt_state.head[obj] == old(rt_state).head[obj]);
                }
                assert forall|obj: ObjId|
                    rt_state.head.contains_key(obj) && !rt_state.registered.contains_key(
                        obj,
                    ) implies rt_state.head[obj].value == INITIAL_VERSION by {
                    assert(old(rt_state).head.contains_key(obj));
                    assert(!old(rt_state).registered.contains_key(obj));
                    assert(old(rt_state).head[obj].value == INITIAL_VERSION);
                }
                assert forall|obj: ObjId, ver: SeqNum|
                    rt_state.head.contains_key(obj) && ver.value > INITIAL_VERSION && ver.value
                        <= rt_state.head[obj].value implies rt_state.ctx.committed_keys.contains(
                    (obj, ver),
                ) by {
                    assert(old(rt_state).ctx.committed_keys.contains((obj, ver)));
                }
            }
        }
        id
    }
}

} // verus!
