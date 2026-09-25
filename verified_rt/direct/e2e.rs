// Copyright (c) Mysten Labs, Inc.
// SPDX-License-Identifier: Apache-2.0
//! End-to-end refinement demo: a **verified** driver that runs a concrete
//! three-task log through the real runtime, harvests the terminal write
//! permits at quiescence, and instantiates
//! `theorem_runtime_refines_sequential` on the resulting non-empty state.
//!
//! Unlike the smoke cases (external_body drivers for arbitrary workloads),
//! this driver is checked by Verus end to end: every spawn precondition, the
//! ghost registered-view evolution, the harvest, and the final theorem
//! premises are discharged for the concrete log
//!
//! ```text
//!   T1: w{x}   T2: w{x, y}   T3: w{y}
//! ```
//!
//! so the top theorem is exercised on real harvested versions (x@4, y@4)
//! rather than the empty map. The only unverified pieces on this path are the
//! pre-existing substrate primitives (pool/store construction, DashMap
//! retrieval inside `take_terminal_cell`, the task bodies).
use std::sync::Arc;

use super::harness::DirectStore;
use crate::framework::refinement::abstraction;
use crate::framework::sequential_model::{
    access_count, log_task_ids, log_well_formed, sequential_execution, sequential_step,
    ExecutionState, Transaction,
};
use crate::framework::store::{StoreHandle, TaskStore};
use crate::framework::types::*;
use crate::verified_rt::state::theorem_runtime_refines_sequential;
use crate::verified_rt::vdc::{first_seq_for_obj, obj_versions_access_set};
use crate::verified_rt::{
    harvest_terminal_permit, spawn_task_verified_concurrent, ConcurrentRtState, InMemoryStore,
    TaskSpec, TrustedPool, TrustedVdc,
};
use vstd::map::Map;
use vstd::prelude::*;
use vstd::seq::Seq;
use vstd::set::Set;

verus! {

/// Pool/store construction only — no ghost claims, no postconditions.
#[verifier::external_body]
fn e2e_pool_store(workers: usize) -> (TrustedPool, Arc<DirectStore>) {
    (TrustedPool::new(workers), Arc::new(StoreHandle::new(InMemoryStore::new())))
}

/// `first_seq_for_obj` resolves to index 0 when `obj` sits at the front.
proof fn lemma_first_seq_at_zero(ovs: Seq<(ObjId, SeqNum)>, obj: ObjId)
    requires
        ovs.len() > 0,
        ovs[0].0 == obj,
    ensures
        first_seq_for_obj(ovs, obj) == ovs[0].1,
{
    assert(0 <= 0 < ovs.len() && ovs[0].0 == obj && (forall|j: int|
        #![auto]
        0 <= j < 0 ==> ovs[j].0 != obj));
    let i = choose|i: int|
        0 <= i < ovs.len() && #[trigger] ovs[i].0 == obj && forall|j: int|
            #![auto]
            0 <= j < i ==> ovs[j].0 != obj;
    if i != 0 {
        assert(ovs[0].0 != obj);
        assert(false);
    }
}

/// `first_seq_for_obj` resolves to index 1 when `obj` first appears there.
proof fn lemma_first_seq_at_one(ovs: Seq<(ObjId, SeqNum)>, obj: ObjId)
    requires
        ovs.len() > 1,
        ovs[1].0 == obj,
        ovs[0].0 != obj,
    ensures
        first_seq_for_obj(ovs, obj) == ovs[1].1,
{
    assert(0 <= 1 < ovs.len() && ovs[1].0 == obj && (forall|j: int|
        #![auto]
        0 <= j < 1 ==> ovs[j].0 != obj));
    let i = choose|i: int|
        0 <= i < ovs.len() && #[trigger] ovs[i].0 == obj && forall|j: int|
            #![auto]
            0 <= j < i ==> ovs[j].0 != obj;
    if i == 0 {
        assert(false);
    } else if i != 1 {
        assert(ovs[1].0 != obj);
        assert(false);
    }
}

/// Run the concrete three-task log end to end and instantiate the top
/// refinement theorem on the harvested terminal permits.
pub fn run_refinement_e2e() -> (ok: bool) {
    broadcast use vstd::map::group_map_axioms;
    broadcast use vstd::set::group_set_axioms;
    broadcast use vstd::seq::group_seq_axioms;

    let x = ObjId { id: 1 };
    let y = ObjId { id: 2 };
    let s2 = SeqNum { value: INITIAL_VERSION };
    let s3 = SeqNum { value: INITIAL_VERSION + 1 };
    let s4 = SeqNum { value: INITIAL_VERSION + 2 };
    proof {
        assert(x != y);
        assert(s2.next_spec() == s3);
        assert(s3.next_spec() == s4);
    }

    let (pool, store) = e2e_pool_store(2);
    let (vdc, Tracked(mut vdc_state)) = TrustedVdc::new();
    let vdc = Arc::new(vdc);

    // --- init: two objects at INITIAL_VERSION -------------------------------
    let ghost init_head = Map::<ObjId, SeqNum>::empty().insert(x, s2).insert(y, s2);
    proof {
        assert(init_head.dom() =~= Set::empty().insert(x).insert(y));
        assert(init_head.dom().finite());
    }
    let tracked (mut conc_state, initial_permits) = vdc.init_concurrent_state(init_head);
    let mut init_objs: Vec<ObjId> = Vec::new();
    init_objs.push(x);
    init_objs.push(y);
    proof {
        assert(init_objs@.len() == 2);
        assert(init_objs@[0] == x && init_objs@[1] == y);
        assert(init_head.contains_key(x) && init_head[x] == s2);
        assert(init_head.contains_key(y) && init_head[y] == s2);
        assert forall|i: int|
            #![auto]
            0 <= i < init_objs@.len() implies initial_permits.contains_key(init_objs@[i])
            && initial_permits[init_objs@[i]].obj == init_objs@[i]
            && initial_permits[init_objs@[i]].version().value == INITIAL_VERSION
            && initial_permits[init_objs@[i]].wf() by {
            let o = init_objs@[i];
            assert(o == x || o == y);
            assert(init_head.contains_key(o));
        }
    }
    let ghost initial_permits0 = initial_permits;
    vdc.pre_publish_initial_cells(&init_objs, Tracked(initial_permits), Tracked(&mut vdc_state));
    proof {
        // Genesis recorded each object's authority id — and it is the same id
        // this conc_state's invariants carry (init_concurrent_state ensures).
        assert(vdc_state.auth_ids().contains_key(x) && vdc_state.auth_ids()[x]
            == initial_permits0[x].auth_id);
        assert(vdc_state.auth_ids().contains_key(y) && vdc_state.auth_ids()[y]
            == initial_permits0[y].auth_id);
        assert(vdc_state.auth_ids()[x] == conc_state.invariants@[x].constant().1);
        assert(vdc_state.auth_ids()[y] == conc_state.invariants@[y].constant().1);
    }

    // --- T1: w{x} -----------------------------------------------------------
    let mut ov1: Vec<(ObjId, SeqNum)> = Vec::new();
    ov1.push((x, s2));
    let ghost v1 = ov1@;
    let spec1 = match TaskSpec::try_new(ov1) {
        Some(s) => s,
        None => {
            return false;
        },
    };
    let t1 = match vdc.next_task_id_with_state(Tracked(&mut vdc_state)) {
        Some(task) => task,
        None => return false,
    };
    let ghost tid1 = t1.id();
    proof {
        assert(v1.len() == 1 && v1[0] == (x, s2));
        assert forall|o: ObjId| #![auto] obj_versions_access_set(v1).contains(o) <==> o == x by {
            if o == x {
                assert(v1[0].0 == o);
            }
        }
        assert(obj_versions_access_set(v1) =~= Set::empty().insert(x));
        lemma_first_seq_at_zero(v1, x);
        assert(vdc_state.registered() =~= Map::<ObjId, SeqNum>::empty());
    }
    let ghost reg0 = vdc_state.registered();
    let h1 = spawn_task_verified_concurrent(
        &pool,
        store.clone(),
        vdc.clone(),
        spec1,
        t1,
        Tracked(&mut vdc_state),
        Tracked(&mut conc_state),
        |st: &TaskStore<InMemoryStore<u64>>| -> ((), Vec<(ObjId, u64)>)
            {
                let mut w: Vec<(ObjId, u64)> = Vec::new();
                w.push((ObjId { id: 1 }, 10u64));
                ((), w)
            },
    );
    let ghost reg1 = vdc_state.registered();
    proof {
        assert(reg1.dom() == reg0.dom().union(obj_versions_access_set(v1)));
        assert(reg1.dom() =~= Set::empty().insert(x));
        assert(reg1.contains_key(x) && reg1[x] == s3);
    }

    // --- T2: w{x, y} --------------------------------------------------------
    let mut ov2: Vec<(ObjId, SeqNum)> = Vec::new();
    ov2.push((x, s3));
    ov2.push((y, s2));
    let ghost v2 = ov2@;
    let spec2 = match TaskSpec::try_new(ov2) {
        Some(s) => s,
        None => {
            return false;
        },
    };
    let t2 = match vdc.next_task_id_with_state(Tracked(&mut vdc_state)) {
        Some(task) => task,
        None => return false,
    };
    let ghost tid2 = t2.id();
    proof {
        assert(v2.len() == 2 && v2[0] == (x, s3) && v2[1] == (y, s2));
        assert forall|o: ObjId|
            #![auto]
            obj_versions_access_set(v2).contains(o) <==> (o == x || o == y) by {
            if o == x {
                assert(v2[0].0 == o);
            } else if o == y {
                assert(v2[1].0 == o);
            }
        }
        assert(obj_versions_access_set(v2) =~= Set::empty().insert(x).insert(y));
        lemma_first_seq_at_zero(v2, x);
        lemma_first_seq_at_one(v2, y);
    }
    let h2 = spawn_task_verified_concurrent(
        &pool,
        store.clone(),
        vdc.clone(),
        spec2,
        t2,
        Tracked(&mut vdc_state),
        Tracked(&mut conc_state),
        |st: &TaskStore<InMemoryStore<u64>>| -> ((), Vec<(ObjId, u64)>)
            {
                let mut w: Vec<(ObjId, u64)> = Vec::new();
                w.push((ObjId { id: 1 }, 20u64));
                w.push((ObjId { id: 2 }, 21u64));
                ((), w)
            },
    );
    let ghost reg2 = vdc_state.registered();
    proof {
        assert(reg2.dom() == reg1.dom().union(obj_versions_access_set(v2)));
        assert(reg2.dom() =~= Set::empty().insert(x).insert(y));
        assert(reg2.contains_key(x) && reg2[x] == s4);
        assert(reg2.contains_key(y) && reg2[y] == s3);
    }

    // --- T3: w{y} -----------------------------------------------------------
    let mut ov3: Vec<(ObjId, SeqNum)> = Vec::new();
    ov3.push((y, s3));
    let ghost v3 = ov3@;
    let spec3 = match TaskSpec::try_new(ov3) {
        Some(s) => s,
        None => {
            return false;
        },
    };
    let t3 = match vdc.next_task_id_with_state(Tracked(&mut vdc_state)) {
        Some(task) => task,
        None => return false,
    };
    let ghost tid3 = t3.id();
    proof {
        assert(v3.len() == 1 && v3[0] == (y, s3));
        assert forall|o: ObjId| #![auto] obj_versions_access_set(v3).contains(o) <==> o == y by {
            if o == y {
                assert(v3[0].0 == o);
            }
        }
        assert(obj_versions_access_set(v3) =~= Set::empty().insert(y));
        lemma_first_seq_at_zero(v3, y);
    }
    let h3 = spawn_task_verified_concurrent(
        &pool,
        store.clone(),
        vdc.clone(),
        spec3,
        t3,
        Tracked(&mut vdc_state),
        Tracked(&mut conc_state),
        |st: &TaskStore<InMemoryStore<u64>>| -> ((), Vec<(ObjId, u64)>)
            {
                let mut w: Vec<(ObjId, u64)> = Vec::new();
                w.push((ObjId { id: 2 }, 30u64));
                ((), w)
            },
    );
    let ghost reg3 = vdc_state.registered();
    proof {
        assert(reg3.dom() == reg2.dom().union(obj_versions_access_set(v3)));
        assert(reg3.dom() =~= Set::empty().insert(x).insert(y));
        assert(reg3.contains_key(x) && reg3[x] == s4);
        assert(reg3.contains_key(y) && reg3[y] == s4);
    }

    // --- quiescence + harvest ----------------------------------------------
    let (_, Tracked(completed1)) = match h1.join_with_completion() {
        Ok(out) => out,
        Err(_) => return false,
    };
    let (_, Tracked(completed2)) = match h2.join_with_completion() {
        Ok(out) => out,
        Err(_) => return false,
    };
    let (_, Tracked(completed3)) = match h3.join_with_completion() {
        Ok(out) => out,
        Err(_) => return false,
    };

    proof {
        vdc.close(&mut vdc_state);
    }
    harvest_terminal_permit(&vdc, x, s4, Tracked(&mut vdc_state), Tracked(&mut conc_state));
    harvest_terminal_permit(&vdc, y, s4, Tracked(&mut vdc_state), Tracked(&mut conc_state));

    // --- the theorem, on real harvested data --------------------------------
    proof {
        let txn1 = Transaction { task_id: tid1, access_set: Set::empty().insert(x) };
        let txn2 = Transaction { task_id: tid2, access_set: Set::empty().insert(x).insert(y) };
        let txn3 = Transaction { task_id: tid3, access_set: Set::empty().insert(y) };
        let log1 = seq![txn1];
        let log2 = seq![txn1, txn2];
        let log = seq![txn1, txn2, txn3];
        assert(log.drop_last() =~= log2);
        assert(log.last() == txn3);
        assert(log2.drop_last() =~= log1);
        assert(log2.last() == txn2);
        assert(log1.drop_last() =~= Seq::<Transaction>::empty());
        assert(log1.last() == txn1);

        // Task-ID distinctness (from next_task_id freshness).
        assert(tid1 != tid2 && tid1 != tid3 && tid2 != tid3);
        assert(log_well_formed(log));

        // access_count characterization.
        assert forall|o: ObjId|
            #![auto]
            access_count(log, o) == (if o == x {
                2nat
            } else if o == y {
                2nat
            } else {
                0nat
            }) by {
            assert(access_count(Seq::<Transaction>::empty(), o) == 0);
            assert(txn1.access_set.contains(o) <==> o == x);
            assert(txn2.access_set.contains(o) <==> (o == x || o == y));
            assert(txn3.access_set.contains(o) <==> o == y);
            assert(access_count(log1, o) == access_count(Seq::<Transaction>::empty(), o) + (
            if txn1.access_set.contains(o) {
                1nat
            } else {
                0nat
            }));
            assert(access_count(log2, o) == access_count(log1, o) + (if txn2.access_set.contains(
                o,
            ) {
                1nat
            } else {
                0nat
            }));
            assert(access_count(log, o) == access_count(log2, o) + (if txn3.access_set.contains(o) {
                1nat
            } else {
                0nat
            }));
        }

        // Concrete sequential execution: {x: 4, y: 4}.
        reveal_with_fuel(sequential_execution, 4);
        let st0 = ExecutionState::init();
        let st1 = sequential_step(st0, txn1);
        let st2 = sequential_step(st1, txn2);
        let st3 = sequential_step(st2, txn3);
        assert(sequential_execution(log1) == st1);
        assert(sequential_execution(log2) == st2);
        assert(sequential_execution(log) == st3);
        assert(st1.object_versions =~= Map::<ObjId, SeqNum>::empty().insert(x, s3));
        assert(st2.object_versions =~= Map::<ObjId, SeqNum>::empty().insert(x, s4).insert(y, s3));
        assert(st3.object_versions =~= Map::<ObjId, SeqNum>::empty().insert(x, s4).insert(y, s4));
        assert(sequential_execution(log).well_formed());

        // Harvested head: {x: s4, y: s4}.
        assert(conc_state.terminal_permits@.dom() =~= Set::empty().insert(x).insert(y));
        assert(conc_state.terminal_permits@[x].version() == s4);
        assert(conc_state.terminal_permits@[y].version() == s4);
        let completed = Set::empty().insert(completed1.task_id()).insert(
            completed2.task_id(),
        ).insert(completed3.task_id());
        assert(completed =~= log_task_ids(log));
        let dep = DepState { head: conc_state.head(), completed_tasks: completed };
        assert(abstraction(dep).well_formed());

        // Residual premises, discharged concretely for this log.
        assert forall|o: ObjId| #![auto] INITIAL_VERSION + access_count(log, o) <= MAX_VERSION by {}
        assert forall|o: ObjId|
            #![auto]
            conc_state.terminal_permits@.contains_key(o)
                ==> conc_state.terminal_permits@[o].version().value == INITIAL_VERSION
                + access_count(log, o) by {}
        assert forall|o: ObjId|
            #![auto]
            access_count(log, o) > 0 ==> conc_state.terminal_permits@.contains_key(o) by {}

        theorem_runtime_refines_sequential(&conc_state, completed, log);
        assert(abstraction(dep) == sequential_execution(log));
    }
    true
}

} // verus!
