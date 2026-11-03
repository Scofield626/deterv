//! Verified loop driver: arbitrary-length two-object access chains plus an empty-footprint task.
use std::sync::Arc;

use super::runtime::DirectStore;
use crate::framework::spec::sequential::sequential_execution;
use crate::framework::spec::task::TaskOutput;
use crate::framework::store::{StoreHandle, TaskStore};
use crate::framework::types::*;
use crate::verified_rt::pool::no_pool_job_panics;
use crate::verified_rt::task::spawn_task;
use crate::verified_rt::vdc::{first_seq_for_obj, obj_versions_access_set};
use crate::verified_rt::{
    finish_run, Authorities, InMemoryStore, TaskHandle, TaskSpec, TrustedPool, Vdc,
};
use vstd::prelude::*;

verus! {

/// Construction only; carries no history, execution, or completion claims.
#[verifier::external_body]
fn e2e_pool_store(workers: usize) -> (TrustedPool, Arc<DirectStore>) {
    (TrustedPool::new(workers), Arc::new(StoreHandle::new(InMemoryStore::new())))
}

pub fn run_refinement_e2e() -> bool
    requires
        no_pool_job_panics(),
{
    let (mut vdc, Tracked(mut state)) = Vdc::new();
    let (results, _) = finish_run::<()>(&mut vdc, Vec::new(), Vec::new(), Tracked(&mut state));
    results.len() == 0 && run_refinement_chain(3) && run_refinement_chain(0)
}

pub fn run_refinement_chain(count: u64) -> (ok: bool)
    requires
        count < MAX_VERSION - INITIAL_VERSION,
        no_pool_job_panics(),
{
    broadcast use vstd::imap::group_imap_lemmas;
    broadcast use vstd::iset::group_iset_lemmas;
    broadcast use vstd::seq::group_seq_axioms;

    let x = ObjId { id: 1 };
    let y = ObjId { id: 2 };
    let initial = SeqNum { value: INITIAL_VERSION };
    let (pool, store) = e2e_pool_store(2);
    let (mut vdc, Tracked(mut state)) = Vdc::with_capacity(2);
    let ghost head = IMap::<ObjId, SeqNum>::empty().insert(x, initial).insert(y, initial);
    let tracked (authorities, permits) = Authorities::new(head);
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
    vdc.register_initial_permissions(&objects, Tracked(permits), Tracked(&mut state));
    proof {
        assert(objects@ == seq![x, y]);
        assert forall|obj: ObjId| #[trigger]
            state.auth_ids().contains_key(obj) <==> obj == x || obj == y by {}
        assert(state.auth_ids().dom() =~= ISet::<ObjId>::empty().insert(x).insert(y));
        assert(state.auth_ids()[x] == authority);
        assert(authorities.handles[x].constant().1 == authority);
        assert(state.auth_ids()[y] == authority_y);
        assert(authorities.handles[y].constant().1 == authority_y);
    }
    let ghost auth_ids = state.auth_ids();
    let mut handles: Vec<TaskHandle<()>> = Vec::new();
    let mut i = 0u64;
    while i < count
        invariant
            i <= count,
            count < MAX_VERSION - INITIAL_VERSION,
            state.wf(),
            vdc.cells_match(state),
            vdc.allocations_wf(state),
            authorities.wf(),
            state.auth_ids() == auth_ids,
            forall|obj: ObjId| #[trigger]
                auth_ids.contains_key(obj) ==> authorities.handles.contains_key(obj)
                    && auth_ids[obj] == authorities.handles[obj].constant().1,
            !state.is_closed(),
            state.completed() == ISet::<TaskId>::empty(),
            state.auth_ids().dom() == ISet::<ObjId>::empty().insert(x).insert(y),
            state.log().len() == i,
            handles.len() == i,
            state.registered() == if i == 0 {
                IMap::<ObjId, SeqNum>::empty()
            } else {
                IMap::<ObjId, SeqNum>::empty().insert(
                    x,
                    SeqNum { value: (INITIAL_VERSION + i) as u64 },
                ).insert(y, SeqNum { value: (INITIAL_VERSION + i) as u64 })
            },
            forall|j: int|
                0 <= j < handles.len() ==> (#[trigger] handles@[j]).wf() && handles@[j].task_id()
                    == state.log()[j].task_id && state.registered_outputs(
                    handles@[j].task_id(),
                    handles@[j].outputs(),
                ),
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
            assert(obj_versions_access_set(ovs) =~= ISet::<ObjId>::empty().insert(x).insert(y));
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
        let handle = spawn_task(
            &pool,
            store.clone(),
            &mut vdc,
            spec,
            task,
            Tracked(&mut state),
            Tracked(&authorities),
            Ghost(
                |_inputs: IMap<ObjId, u64>| TaskOutput { result: (), writes: seq![(x, i), (y, i)] },
            ),
            move |_view: &TaskStore<InMemoryStore<u64>>| -> (out: ((), Vec<(ObjId, u64)>))
                ensures
                    out.1@ == seq![(x, i), (y, i)],
                {
                    let mut writes = Vec::new();
                    writes.push((x, i));
                    writes.push((y, i));
                    assert(writes@ =~= seq![(x, i), (y, i)]);
                    ((), writes)
                },
        );
        proof {
            assert(state.registered() =~= IMap::<ObjId, SeqNum>::empty().insert(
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
    let empty_handle = spawn_task(
        &pool,
        store,
        &mut vdc,
        empty,
        task,
        Tracked(&mut state),
        Tracked(&authorities),
        Ghost(
            |_inputs: IMap<ObjId, u64>|
                TaskOutput { result: (), writes: Seq::<(ObjId, u64)>::empty() },
        ),
        |_view: &TaskStore<InMemoryStore<u64>>| -> (out: ((), Vec<(ObjId, u64)>))
            ensures
                out.1@ == Seq::<(ObjId, u64)>::empty(),
            { ((), Vec::new()) },
    );
    handles.push(empty_handle);
    let ghost log = state.log();
    let mut terminals = Vec::new();
    if count > 0 {
        let terminal = SeqNum { value: INITIAL_VERSION + count };
        terminals.push((x, terminal));
        terminals.push((y, terminal));
    }
    // `finish_run` joins every task, collects every terminal permit, and applies finish.

    proof {
        assert forall|obj: ObjId| #[trigger] state.registered().contains_key(obj) implies exists|
            i: int,
        |
            0 <= i < terminals.len() && (#[trigger] terminals@[i]).0 == obj by {
            if obj == x {
                assert(terminals@[0].0 == obj);
            } else {
                assert(terminals@[1].0 == obj);
            }
        }
    }
    let (results, Tracked(permits)) = finish_run(&mut vdc, handles, terminals, Tracked(&mut state));
    proof {
        assert(results.len() == count + 1);
        assert(state.final_state(permits) == sequential_execution(log));
    }
    true
}

} // verus!
