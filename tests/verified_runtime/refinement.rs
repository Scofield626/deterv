//! Verified loop driver: arbitrary-length two-object access chains plus an empty-footprint task.
use std::sync::Arc;

use super::runtime::DirectStore;
use crate::framework::spec::sequential::{log_task_ids, sequential_execution};
use crate::framework::spec::task::{agrees_on, reads_determine_output, TaskSemantics};
use crate::framework::store::{StoreGenesis, StoreHandle, TaskStore};
use crate::framework::types::*;
use crate::verified_rt::task::{collect_terminal_permit, spawn_task};
use crate::verified_rt::vdc::{first_seq_for_obj, obj_versions_access_set};
use crate::verified_rt::{
    Authorities, InMemoryStore, TaskHandle, TaskSpec, TerminalPermits, TrustedPool, Vdc,
};
use vstd::prelude::*;

verus! {

/// Construction only; carries no history, execution, or completion claims.
#[verifier::external_body]
fn e2e_pool_store(workers: usize) -> (out: (
    TrustedPool,
    Arc<DirectStore>,
    Tracked<StoreGenesis<u64>>,
))
    ensures
        out.2@.store_id() == out.1.id(),
        out.2@.unminted() == ISet::<ObjId>::full(),
{
    let (store, genesis) = StoreHandle::new(InMemoryStore::new());
    (TrustedPool::new(workers), Arc::new(store), genesis)
}

pub open spec fn value_or_zero(value: Option<u64>) -> u64 {
    match value {
        Some(value) => value,
        None => 0,
    }
}

pub fn run_refinement_e2e() -> bool {
    run_refinement_chain(3) && run_refinement_chain(0)
}

pub fn run_refinement_chain(count: u64) -> (ok: bool)
    requires
        count < MAX_VERSION - INITIAL_VERSION,
{
    broadcast use vstd::imap::group_imap_lemmas;
    broadcast use vstd::iset::group_iset_lemmas;
    broadcast use vstd::seq::group_seq_axioms;

    let x = ObjId { id: 1 };
    let y = ObjId { id: 2 };
    let initial = SeqNum { value: INITIAL_VERSION };
    let (pool, store, Tracked(mut genesis)) = e2e_pool_store(2);
    let (mut vdc, Tracked(mut state)) = Vdc::with_capacity(2);
    let ghost head = IMap::<ObjId, SeqNum>::empty().insert(x, initial).insert(y, initial);
    let tracked (authorities, permits) = Authorities::new(head, &mut genesis);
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
    let mut handles: Vec<TaskHandle<u64, ()>> = Vec::new();
    let mut i = 0u64;
    while i < count
        invariant
            i <= count,
            count < MAX_VERSION - INITIAL_VERSION,
            state.wf(),
            vdc.cells_match(state),
            vdc.allocations_wf(state),
            authorities.wf(),
            authorities.store_id == store.id(),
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
                    == state.log()[j].task_id,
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
        // Each task copies `x` into `y`, then writes its index to `x`.
        let ghost semantics: TaskSemantics<u64, ()> = |inputs: IMap<ObjId, u64>|
            ((), seq![(x, i), (y, value_or_zero(inputs.get(x)))]);
        proof {
            let reads = obj_versions_access_set(spec.view());
            assert forall|inputs: IMap<ObjId, u64>| #[trigger]
                reads_determine_output(semantics, inputs, reads) by {
                assert forall|other: IMap<ObjId, u64>| #[trigger]
                    agrees_on(inputs, other, reads) implies semantics(inputs) == semantics(
                    other,
                ) by {
                    assert(reads.contains(x));
                }
            }
        }
        let handle = spawn_task(
            &pool,
            store.clone(),
            &mut vdc,
            spec,
            task,
            Tracked(&mut state),
            Tracked(&authorities),
            Ghost(semantics),
            move |view: &TaskStore<InMemoryStore<u64>>| -> (out: ((), Vec<(ObjId, u64)>))
                ensures
                    out.1@ == seq![(x, i), (y, value_or_zero(view.inputs().get(x)))],
                {
                    let seen = match view.read(&x) {
                        Some(value) => value,
                        None => 0,
                    };
                    let mut writes = Vec::new();
                    writes.push((x, i));
                    writes.push((y, seen));
                    assert(writes@ =~= seq![(x, i), (y, seen)]);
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
    let ghost nothing: TaskSemantics<u64, ()> = |inputs| ((), Seq::empty());
    let empty_handle = spawn_task(
        &pool,
        store,
        &mut vdc,
        empty,
        task,
        Tracked(&mut state),
        Tracked(&authorities),
        Ghost(nothing),
        |_view: &TaskStore<InMemoryStore<u64>>| -> (out: ((), Vec<(ObjId, u64)>))
            ensures
                out.1@ == Seq::<(ObjId, u64)>::empty(),
            { ((), Vec::new()) },
    );
    handles.push(empty_handle);
    let ghost log = state.log();
    proof {
        vdc.close(&mut state);
    }
    while handles.len() > 0
        invariant
            count < MAX_VERSION - INITIAL_VERSION,
            state.wf(),
            vdc.cells_match(state),
            state.auth_ids().dom() == ISet::<ObjId>::empty().insert(x).insert(y),
            state.completed().subset_of(log_task_ids(log)),
            state.is_closed(),
            state.log() == log,
            state.claimed_terminal_objects() == ISet::<ObjId>::empty(),
            state.registered() == if count == 0 {
                IMap::<ObjId, SeqNum>::empty()
            } else {
                IMap::<ObjId, SeqNum>::empty().insert(
                    x,
                    SeqNum { value: (INITIAL_VERSION + count) as u64 },
                ).insert(y, SeqNum { value: (INITIAL_VERSION + count) as u64 })
            },
            handles.len() <= log.len(),
            forall|j: int|
                0 <= j < handles.len() ==> (#[trigger] handles@[j]).wf() && handles@[j].task_id()
                    == log[j].task_id,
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
    let tracked mut terminal_permits = TerminalPermits::empty();
    if count > 0 {
        collect_terminal_permit(
            &mut vdc,
            x,
            SeqNum { value: INITIAL_VERSION + count },
            Tracked(&mut state),
            Tracked(&mut terminal_permits),
        );
        collect_terminal_permit(
            &mut vdc,
            y,
            SeqNum { value: INITIAL_VERSION + count },
            Tracked(&mut state),
            Tracked(&mut terminal_permits),
        );
    }
    proof {
        assert(state.completed() =~= log_task_ids(log)) by {
            assert forall|tid: TaskId| #[trigger]
                log_task_ids(log).contains(tid) implies state.completed().contains(tid) by {
                let j = choose|j: int| 0 <= j < log.len() && #[trigger] log[j].task_id == tid;
            }
        }
        state.finish(&terminal_permits);
        assert(state.final_state(terminal_permits) == sequential_execution(log));
    }
    true
}

} // verus!
