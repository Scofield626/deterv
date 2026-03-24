// Copyright (c) Mysten Labs, Inc.
// SPDX-License-Identifier: Apache-2.0
#![deny(unsafe_code)]
use super::vdc::{obj_versions_write_set, task_spec_well_formed, TrustedVdc};
use crate::framework::concurrent_ghost::{init_obj_invariant, ObjInvariant, WriteFrag};
use crate::framework::types::*;
use vstd::map::{group_map_axioms, Map};
use vstd::prelude::*;
use vstd::set::{group_set_axioms, Set};

verus! {

/// Per-object concurrent commit state paired with the verified runtime.
///
/// Head advancement happens on the *worker* side via per-object fragment
/// commits (`commit_one`), not on the coordinator side.  The coordinator
/// only needs the VDC registration state and the fragment pool.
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

proof fn lemma_insert_preserves_wf(
    rest_invariants: Map<ObjId, ObjInvariant>,
    rest_frag_pool: Map<ObjId, WriteFrag>,
    obj: ObjId,
    inv: ObjInvariant,
    frag: WriteFrag,
)
    requires
        forall|inv_obj: ObjId|
            rest_invariants.contains_key(inv_obj) ==> rest_invariants[inv_obj].constant().0
                == inv_obj,
        rest_frag_pool.dom().subset_of(rest_invariants.dom()),
        forall|pool_obj: ObjId|
            rest_frag_pool.contains_key(pool_obj) ==> rest_invariants.contains_key(pool_obj)
                && rest_invariants[pool_obj].constant().0 == pool_obj
                && rest_invariants[pool_obj].constant().1 == rest_frag_pool[pool_obj].auth_id
                && rest_frag_pool[pool_obj].obj == pool_obj
                && rest_frag_pool[pool_obj].version().value == INITIAL_VERSION
                && rest_frag_pool[pool_obj].wf(),
        !rest_invariants.contains_key(obj),
        inv.constant().0 == obj,
        inv.constant().1 == frag.auth_id,
        frag.obj == obj,
        frag.version().value == INITIAL_VERSION,
        frag.wf(),
    ensures
        forall|inv_obj: ObjId|
            rest_invariants.insert(obj, inv).contains_key(inv_obj) ==> rest_invariants.insert(
                obj,
                inv,
            )[inv_obj].constant().0 == inv_obj,
        rest_frag_pool.insert(obj, frag).dom().subset_of(rest_invariants.insert(obj, inv).dom()),
        forall|pool_obj: ObjId|
            rest_frag_pool.insert(obj, frag).contains_key(pool_obj) ==> rest_invariants.insert(
                obj,
                inv,
            ).contains_key(pool_obj) && rest_invariants.insert(obj, inv)[pool_obj].constant().0
                == pool_obj && rest_invariants.insert(obj, inv)[pool_obj].constant().1
                == rest_frag_pool.insert(obj, frag)[pool_obj].auth_id && rest_frag_pool.insert(
                obj,
                frag,
            )[pool_obj].obj == pool_obj && rest_frag_pool.insert(
                obj,
                frag,
            )[pool_obj].version().value == INITIAL_VERSION && rest_frag_pool.insert(
                obj,
                frag,
            )[pool_obj].wf(),
{
    broadcast use group_map_axioms;

    assert forall|inv_obj: ObjId|
        rest_invariants.insert(obj, inv).contains_key(inv_obj) implies rest_invariants.insert(
        obj,
        inv,
    )[inv_obj].constant().0 == inv_obj by {
        if inv_obj != obj {
            assert(rest_invariants.contains_key(inv_obj));
        }
    }
    assert(rest_frag_pool.insert(obj, frag).dom().subset_of(
        rest_invariants.insert(obj, inv).dom(),
    ));
    assert forall|pool_obj: ObjId|
        rest_frag_pool.insert(obj, frag).contains_key(pool_obj) implies rest_invariants.insert(
        obj,
        inv,
    ).contains_key(pool_obj) && rest_invariants.insert(obj, inv)[pool_obj].constant().0 == pool_obj
        && rest_invariants.insert(obj, inv)[pool_obj].constant().1 == rest_frag_pool.insert(
        obj,
        frag,
    )[pool_obj].auth_id && rest_frag_pool.insert(obj, frag)[pool_obj].obj == pool_obj
        && rest_frag_pool.insert(obj, frag)[pool_obj].version().value == INITIAL_VERSION
        && rest_frag_pool.insert(obj, frag)[pool_obj].wf() by {
        if pool_obj != obj {
            assert(rest_frag_pool.contains_key(pool_obj));
            assert(rest_invariants.insert(obj, inv)[pool_obj] == rest_invariants[pool_obj]);
            assert(rest_frag_pool.insert(obj, frag)[pool_obj] == rest_frag_pool[pool_obj]);
        }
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

        state
    } else {
        broadcast use group_map_axioms;
        broadcast use group_set_axioms;

        let obj = init_head.dom().choose();
        let version = init_head[obj];
        let rest = init_head.remove(obj);
        init_head.lemma_remove_key_len(obj);
        let tracked mut state = init_concurrent_state_rec(rest);
        let ghost rest_invariants = state.invariants;
        let ghost rest_frag_pool = state.frag_pool;
        let tracked (inv, frag) = init_obj_invariant(obj, version, obj.id as int);
        let ghost invariants = state.invariants.insert(obj, inv);
        state.frag_pool.tracked_insert(obj, frag);
        let tracked state = ConcurrentRtState { invariants, frag_pool: state.frag_pool };
        assert(!rest_invariants.contains_key(obj));
        lemma_insert_preserves_wf(rest_invariants, rest_frag_pool, obj, inv, frag);
        assert(state.wf());
        assert forall|head_obj: ObjId|
            init_head.contains_key(head_obj) implies state.invariants.contains_key(head_obj)
            && state.frag_pool.contains_key(head_obj) && state.invariants[head_obj].constant().0
            == head_obj && state.invariants[head_obj].constant().1
            == state.frag_pool[head_obj].auth_id && state.frag_pool[head_obj].obj == head_obj
            && state.frag_pool[head_obj].version() == init_head[head_obj]
            && state.frag_pool[head_obj].wf() by {
            if head_obj != obj {
                assert(rest.contains_key(head_obj));
                assert(rest[head_obj] == init_head[head_obj]);
            }
        }
        state
    }
}

impl TrustedVdc {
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
}

} // verus!
