// Copyright (c) Mysten Labs, Inc.
// SPDX-License-Identifier: Apache-2.0
#![deny(unsafe_code)]
use super::vdc::{obj_versions_write_set, task_spec_well_formed, TrustedVdc};
use crate::framework::concurrent_ghost::{init_obj_invariant, ObjInvariant, WritePermit};
use crate::framework::types::*;
use vstd::map::{group_map_axioms, Map};
use vstd::prelude::*;
use vstd::set::{group_set_axioms, Set};

verus! {

/// Per-object concurrent commit state paired with the verified runtime.
///
/// Head advancement happens on the *worker* side via per-object write permit
/// commits (`commit_one`), not on the coordinator side.  The coordinator
/// only needs the VDC registration state and the write permit pool.
///
/// `invariants` are shared and never consumed. `write_permit_pool` carries the
/// coordinator-owned write permits that are still available at spawn time.
pub tracked struct ConcurrentRtState {
    pub ghost invariants: Map<ObjId, ObjInvariant>,
    pub tracked write_permit_pool: Map<ObjId, WritePermit>,
}

impl ConcurrentRtState {
    pub open spec fn wf(self) -> bool {
        &&& forall|obj: ObjId|
            #![auto]
            self.invariants.contains_key(obj) ==> self.invariants[obj].constant().0 == obj
        &&& self.write_permit_pool.dom().subset_of(self.invariants.dom())
        &&& forall|obj: ObjId|
            #![auto]
            self.write_permit_pool.contains_key(obj) ==> self.invariants.contains_key(obj)
                && self.invariants[obj].constant().0 == obj && self.invariants[obj].constant().1
                == self.write_permit_pool[obj].auth_id && self.write_permit_pool[obj].obj == obj
                && self.write_permit_pool[obj].version().value == INITIAL_VERSION
                && self.write_permit_pool[obj].wf()
    }
}

proof fn lemma_insert_preserves_wf(
    rest_invariants: Map<ObjId, ObjInvariant>,
    rest_write_permit_pool: Map<ObjId, WritePermit>,
    obj: ObjId,
    inv: ObjInvariant,
    ghost_var: WritePermit,
)
    requires
        forall|inv_obj: ObjId|
            #![auto]
            rest_invariants.contains_key(inv_obj) ==> rest_invariants[inv_obj].constant().0
                == inv_obj,
        rest_write_permit_pool.dom().subset_of(rest_invariants.dom()),
        forall|pool_obj: ObjId|
            #![auto]
            rest_write_permit_pool.contains_key(pool_obj) ==> rest_invariants.contains_key(pool_obj)
                && rest_invariants[pool_obj].constant().0 == pool_obj
                && rest_invariants[pool_obj].constant().1
                == rest_write_permit_pool[pool_obj].auth_id && rest_write_permit_pool[pool_obj].obj
                == pool_obj && rest_write_permit_pool[pool_obj].version().value == INITIAL_VERSION
                && rest_write_permit_pool[pool_obj].wf(),
        !rest_invariants.contains_key(obj),
        inv.constant().0 == obj,
        inv.constant().1 == ghost_var.auth_id,
        ghost_var.obj == obj,
        ghost_var.version().value == INITIAL_VERSION,
        ghost_var.wf(),
    ensures
        forall|inv_obj: ObjId|
            #![auto]
            rest_invariants.insert(obj, inv).contains_key(inv_obj) ==> rest_invariants.insert(
                obj,
                inv,
            )[inv_obj].constant().0 == inv_obj,
        rest_write_permit_pool.insert(obj, ghost_var).dom().subset_of(
            rest_invariants.insert(obj, inv).dom(),
        ),
        forall|pool_obj: ObjId|
            #![auto]
            rest_write_permit_pool.insert(obj, ghost_var).contains_key(pool_obj)
                ==> rest_invariants.insert(obj, inv).contains_key(pool_obj)
                && rest_invariants.insert(obj, inv)[pool_obj].constant().0 == pool_obj
                && rest_invariants.insert(obj, inv)[pool_obj].constant().1
                == rest_write_permit_pool.insert(obj, ghost_var)[pool_obj].auth_id
                && rest_write_permit_pool.insert(obj, ghost_var)[pool_obj].obj == pool_obj
                && rest_write_permit_pool.insert(obj, ghost_var)[pool_obj].version().value
                == INITIAL_VERSION && rest_write_permit_pool.insert(obj, ghost_var)[pool_obj].wf(),
{
    broadcast use group_map_axioms;

    assert forall|inv_obj: ObjId|
        #![auto]
        rest_invariants.insert(obj, inv).contains_key(inv_obj) implies rest_invariants.insert(
        obj,
        inv,
    )[inv_obj].constant().0 == inv_obj by {
        if inv_obj != obj {
            assert(rest_invariants.contains_key(inv_obj));
        }
    }
    assert(rest_write_permit_pool.insert(obj, ghost_var).dom().subset_of(
        rest_invariants.insert(obj, inv).dom(),
    ));
    assert forall|pool_obj: ObjId|
        #![auto]
        rest_write_permit_pool.insert(obj, ghost_var).contains_key(
            pool_obj,
        ) implies rest_invariants.insert(obj, inv).contains_key(pool_obj) && rest_invariants.insert(
        obj,
        inv,
    )[pool_obj].constant().0 == pool_obj && rest_invariants.insert(obj, inv)[pool_obj].constant().1
        == rest_write_permit_pool.insert(obj, ghost_var)[pool_obj].auth_id
        && rest_write_permit_pool.insert(obj, ghost_var)[pool_obj].obj == pool_obj
        && rest_write_permit_pool.insert(obj, ghost_var)[pool_obj].version().value
        == INITIAL_VERSION && rest_write_permit_pool.insert(obj, ghost_var)[pool_obj].wf() by {
        if pool_obj != obj {
            assert(rest_write_permit_pool.contains_key(pool_obj));
            assert(rest_invariants.insert(obj, inv)[pool_obj] == rest_invariants[pool_obj]);
            assert(rest_write_permit_pool.insert(obj, ghost_var)[pool_obj]
                == rest_write_permit_pool[pool_obj]);
        }
    }
}

proof fn init_concurrent_state_rec(init_head: Map<ObjId, SeqNum>) -> (tracked state:
    ConcurrentRtState)
    requires
        init_head.dom().finite(),
        forall|obj: ObjId|
            #![auto]
            init_head.contains_key(obj) ==> init_head[obj].value == INITIAL_VERSION,
    ensures
        state.wf(),
        state.invariants.dom() == init_head.dom(),
        state.write_permit_pool.dom() == init_head.dom(),
        forall|obj: ObjId|
            #![auto]
            init_head.contains_key(obj) ==> state.invariants.contains_key(obj)
                && state.write_permit_pool.contains_key(obj) && state.invariants[obj].constant().0
                == obj && state.invariants[obj].constant().1 == state.write_permit_pool[obj].auth_id
                && state.write_permit_pool[obj].obj == obj && state.write_permit_pool[obj].version()
                == init_head[obj] && state.write_permit_pool[obj].wf(),
    decreases init_head.len(),
{
    if init_head.len() == 0 {
        let tracked write_permit_pool = Map::<ObjId, WritePermit>::tracked_empty();
        let tracked state = ConcurrentRtState { invariants: Map::empty(), write_permit_pool };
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
        let ghost rest_write_permit_pool = state.write_permit_pool;
        let tracked (inv, ghost_var) = init_obj_invariant(obj, version, obj.id as int);
        let ghost invariants = state.invariants.insert(obj, inv);
        state.write_permit_pool.tracked_insert(obj, ghost_var);
        let tracked state = ConcurrentRtState {
            invariants,
            write_permit_pool: state.write_permit_pool,
        };
        assert(!rest_invariants.contains_key(obj));
        lemma_insert_preserves_wf(rest_invariants, rest_write_permit_pool, obj, inv, ghost_var);
        assert(state.wf());
        assert forall|head_obj: ObjId|
            #![auto]
            init_head.contains_key(head_obj) implies state.invariants.contains_key(head_obj)
            && state.write_permit_pool.contains_key(head_obj)
            && state.invariants[head_obj].constant().0 == head_obj
            && state.invariants[head_obj].constant().1 == state.write_permit_pool[head_obj].auth_id
            && state.write_permit_pool[head_obj].obj == head_obj
            && state.write_permit_pool[head_obj].version() == init_head[head_obj]
            && state.write_permit_pool[head_obj].wf() by {
            if head_obj != obj {
                assert(rest.contains_key(head_obj));
                assert(rest[head_obj] == init_head[head_obj]);
            }
        }
        state
    }
}

impl TrustedVdc {
    /// Build the concurrent companion state for per-object write permit commits.
    pub proof fn init_concurrent_state(&self, init_head: Map<ObjId, SeqNum>) -> (tracked state:
        ConcurrentRtState)
        requires
            self.well_formed(),
            init_head.dom().finite(),
            forall|obj: ObjId|
                #![auto]
                init_head.contains_key(obj) ==> init_head[obj].value == INITIAL_VERSION,
        ensures
            state.wf(),
            state.invariants.dom() == init_head.dom(),
            state.write_permit_pool.dom() == init_head.dom(),
            forall|obj: ObjId|
                #![auto]
                init_head.contains_key(obj) ==> state.invariants.contains_key(obj)
                    && state.write_permit_pool.contains_key(obj)
                    && state.invariants[obj].constant().0 == obj
                    && state.invariants[obj].constant().1 == state.write_permit_pool[obj].auth_id
                    && state.write_permit_pool[obj].obj == obj
                    && state.write_permit_pool[obj].version() == init_head[obj]
                    && state.write_permit_pool[obj].wf(),
    {
        init_concurrent_state_rec(init_head)
    }
}

} // verus!
