// Copyright (c) Mysten Labs, Inc.
// SPDX-License-Identifier: Apache-2.0
//! Verified loop driver: arbitrary-length two-object access chains plus an empty-footprint task.
use std::sync::Arc;

use super::runtime::DirectStore;
use crate::framework::sequential_model::{log_task_ids, sequential_execution};
use crate::framework::store::{StoreHandle, TaskStore};
use crate::framework::types::*;
use crate::verified_rt::task::{harvest_terminal_permit, spawn_task_verified_concurrent};
use crate::verified_rt::vdc::{first_seq_for_obj, obj_versions_access_set};
use crate::verified_rt::{InMemoryStore, TaskHandle, TaskSpec, TrustedPool, TrustedVdc};
use vstd::prelude::*;

verus! {

/// Construction only; carries no history, execution, or completion claims.
#[verifier::external_body]
fn e2e_pool_store(workers: usize) -> (TrustedPool, Arc<DirectStore>) {
    (TrustedPool::new(workers), Arc::new(StoreHandle::new(InMemoryStore::new())))
}

pub fn run_refinement_e2e() -> bool {
    run_refinement_chain(3) && run_refinement_chain(0)
}

pub fn run_refinement_chain(count: u64) -> (ok: bool)
    requires
        count < MAX_VERSION - INITIAL_VERSION,
{
    broadcast use vstd::map::group_map_axioms;
    broadcast use vstd::set::group_set_axioms;
    broadcast use vstd::seq::group_seq_axioms;

    let x = ObjId { id: 1 };
    let y = ObjId { id: 2 };
    let initial = SeqNum { value: INITIAL_VERSION };
    let (pool, store) = e2e_pool_store(2);
    let (vdc, Tracked(mut state)) = TrustedVdc::new();
    let vdc = Arc::new(vdc);
    let ghost head = Map::<ObjId, SeqNum>::empty().insert(x, initial).insert(y, initial);
    let tracked (mut concurrent, permits) = vdc.init_concurrent_state(head);
    let mut objects = Vec::new();
    objects.push(x);
    objects.push(y);
    proof {
        assert(head.contains_key(x));
        assert(head[x] == initial);
        assert(head.contains_key(y));
        assert(head[y] == initial);
        assert(objects@ == seq![x, y]);
        assert(permits[y].wf());
        assert(permits[x].wf());
    }
    let ghost authority = permits[x].auth_id;
    let ghost authority_y = permits[y].auth_id;
    vdc.pre_publish_initial_cells(&objects, Tracked(permits), Tracked(&mut state));
    proof {
        assert(objects@ == seq![x, y]);
        assert forall|obj: ObjId| #[trigger]
            state.auth_ids().contains_key(obj) <==> obj == x || obj == y by {}
        assert(state.auth_ids().dom() =~= Set::<ObjId>::empty().insert(x).insert(y));
        assert(state.auth_ids()[x] == authority);
        assert(concurrent.invariants@[x].constant().1 == authority);
        assert(state.auth_ids()[y] == authority_y);
        assert(concurrent.invariants@[y].constant().1 == authority_y);
    }
    let ghost auth_ids = state.auth_ids();
    let ghost invariants = concurrent.invariants@;
    let mut handles: Vec<TaskHandle<()>> = Vec::new();
    let mut i = 0u64;
    while i < count
        invariant
            i <= count,
            count < MAX_VERSION - INITIAL_VERSION,
            vdc.state_matches(state),
            state.terminal_matches(concurrent),
            state.auth_ids() == auth_ids,
            concurrent.invariants@ == invariants,
            forall|obj: ObjId| #[trigger]
                auth_ids.contains_key(obj) ==> invariants.contains_key(obj) && auth_ids[obj]
                    == invariants[obj].constant().1,
            !state.is_closed(),
            state.completed() == Set::<TaskId>::empty(),
            state.auth_ids().dom() == Set::<ObjId>::empty().insert(x).insert(y),
            state.log().len() == i,
            handles.len() == i,
            state.registered() == if i == 0 {
                Map::<ObjId, SeqNum>::empty()
            } else {
                Map::<ObjId, SeqNum>::empty().insert(
                    x,
                    SeqNum { value: (INITIAL_VERSION + i) as u64 },
                ).insert(y, SeqNum { value: (INITIAL_VERSION + i) as u64 })
            },
            forall|j: int|
                0 <= j < handles.len() ==> (#[trigger] handles@[j]).wf() && handles@[j].controller()
                    == state.controller() && handles@[j].task_id() == state.log()[j].task_id,
        decreases count - i,
    {
        let input = SeqNum { value: INITIAL_VERSION + i };
        let mut access = Vec::new();
        access.push((x, input));
        access.push((y, input));
        proof {
            assert(access@ == seq![(x, input), (y, input)]);
        }
        let spec = match TaskSpec::try_new(access) {
            Some(spec) => spec,
            None => return false,
        };
        proof {
            assert(spec.view() == seq![(x, input), (y, input)]);
            let ovs = spec.view();
            assert forall|obj: ObjId| #[trigger]
                obj_versions_access_set(ovs).contains(obj) <==> obj == x || obj == y by {
                if obj_versions_access_set(ovs).contains(obj) {
                    let k = choose|k: int| 0 <= k < ovs.len() && #[trigger] ovs[k].0 == obj;
                    assert(k == 0 || k == 1);
                } else if obj == x {
                    assert(ovs[0].0 == obj);
                } else if obj == y {
                    assert(ovs[1].0 == obj);
                }
            }
            assert(obj_versions_access_set(ovs) =~= Set::<ObjId>::empty().insert(x).insert(y));
            assert forall|obj: ObjId| obj == x || obj == y implies #[trigger] first_seq_for_obj(
                ovs,
                obj,
            ) == input by {
                let index: int = if obj == x {
                    0
                } else {
                    1
                };
                assert(ovs[index].0 == obj);
                assert(forall|j: int| #![auto] 0 <= j < index ==> ovs[j].0 != obj);
                let k = choose|k: int|
                    0 <= k < ovs.len() && #[trigger] ovs[k].0 == obj && forall|j: int|
                        #![auto]
                        0 <= j < k ==> ovs[j].0 != obj;
                assert(k == index);
            }
        }

        let task = match vdc.next_task_id_with_state(Tracked(&mut state)) {
            Some(task) => task,
            None => return false,
        };
        let handle = spawn_task_verified_concurrent(
            &pool,
            store.clone(),
            vdc.clone(),
            spec,
            task,
            Tracked(&mut state),
            Tracked(&mut concurrent),
            move |_view: &TaskStore<InMemoryStore<u64>>| -> ((), Vec<(ObjId, u64)>)
                {
                    let mut writes = Vec::new();
                    writes.push((x, i));
                    writes.push((y, i));
                    ((), writes)
                },
        );
        proof {
            assert(state.registered() =~= Map::<ObjId, SeqNum>::empty().insert(
                x,
                SeqNum { value: (INITIAL_VERSION + i + 1) as u64 },
            ).insert(y, SeqNum { value: (INITIAL_VERSION + i + 1) as u64 }));
        }
        handles.push(handle);
        i += 1;
    }

    // This task has no terminal slot; its join token is still required.
    let empty = match TaskSpec::try_new(Vec::new()) {
        Some(spec) => spec,
        None => return false,
    };
    let task = match vdc.next_task_id_with_state(Tracked(&mut state)) {
        Some(task) => task,
        None => return false,
    };
    let empty_handle = spawn_task_verified_concurrent(
        &pool,
        store,
        vdc.clone(),
        empty,
        task,
        Tracked(&mut state),
        Tracked(&mut concurrent),
        |_view: &TaskStore<InMemoryStore<u64>>| -> ((), Vec<(ObjId, u64)>) { ((), Vec::new()) },
    );
    handles.push(empty_handle);
    let ghost log = state.log();
    proof {
        vdc.close(&mut state);
    }
    while handles.len() > 0
        invariant
            count < MAX_VERSION - INITIAL_VERSION,
            vdc.state_matches(state),
            state.terminal_matches(concurrent),
            state.auth_ids() == auth_ids,
            concurrent.invariants@ == invariants,
            forall|obj: ObjId| #[trigger]
                auth_ids.contains_key(obj) ==> invariants.contains_key(obj) && auth_ids[obj]
                    == invariants[obj].constant().1,
            state.completed().subset_of(log_task_ids(log)),
            state.is_closed(),
            state.log() == log,
            state.harvested() == Set::<ObjId>::empty(),
            state.registered() == if count == 0 {
                Map::<ObjId, SeqNum>::empty()
            } else {
                Map::<ObjId, SeqNum>::empty().insert(
                    x,
                    SeqNum { value: (INITIAL_VERSION + count) as u64 },
                ).insert(y, SeqNum { value: (INITIAL_VERSION + count) as u64 })
            },
            handles.len() <= log.len(),
            forall|j: int|
                0 <= j < handles.len() ==> (#[trigger] handles@[j]).wf() && handles@[j].controller()
                    == state.controller() && handles@[j].task_id() == log[j].task_id,
            forall|j: int|
                handles.len() <= j < log.len() ==> state.completed().contains(
                    #[trigger] log[j].task_id,
                ),
        decreases handles.len(),
    {
        let handle = match handles.pop() {
            Some(handle) => handle,
            None => return false,
        };
        proof {
            assert(log_task_ids(log).contains(handle.task_id()));
        }
        if let Err(_) = handle.join_with_state(Tracked(&mut state)) {
            return false;
        }
    }
    if count > 0 {
        harvest_terminal_permit(
            &vdc,
            x,
            SeqNum { value: INITIAL_VERSION + count },
            Tracked(&mut state),
            Tracked(&mut concurrent),
        );
        harvest_terminal_permit(
            &vdc,
            y,
            SeqNum { value: INITIAL_VERSION + count },
            Tracked(&mut state),
            Tracked(&mut concurrent),
        );
    }
    proof {
        assert(state.completed() =~= log_task_ids(log)) by {
            assert forall|tid: TaskId| #[trigger]
                log_task_ids(log).contains(tid) implies state.completed().contains(tid) by {
                let j = choose|j: int| 0 <= j < log.len() && #[trigger] log[j].task_id == tid;
            }
        }
        state.finish(&concurrent);
        assert(state.final_state(concurrent) == sequential_execution(log));
    }
    true
}

} // verus!
