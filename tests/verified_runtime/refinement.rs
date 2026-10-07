//! Verified loop driver: arbitrary-length two-object access chains plus an empty-footprint task.
use std::sync::Arc;

use super::runtime::DirectStore;
use crate::framework::spec::sequential::{log_task_ids, sequential_execution};
use crate::framework::store::{StoreHandle, TaskStore};
use crate::framework::task::{DeterministicTask, TaskInputs, TaskOutput};
use crate::framework::types::*;
use crate::verified_rt::task::{harvest_terminal_permit, spawn_task};
use crate::verified_rt::vdc::{first_seq_for_obj, obj_versions_access_set};
use crate::verified_rt::{InMemoryStore, TaskHandle, TaskSpec, TrustedPool, Vdc};
use vstd::prelude::*;

verus! {

/// Copy the previous x value to y and replace x with a fixed task input.
pub open spec fn copy_spec(inputs: TaskInputs<u64>, next: u64) -> TaskOutput<u64, ()> {
    let previous = match inputs[ObjId { id: 1 }] {
        Some(value) => value,
        None => 0,
    };
    ((), seq![(ObjId { id: 1 }, next), (ObjId { id: 2 }, previous)])
}

#[cfg(reject_external_input)]
#[verifier::external_body]
fn external_input() -> u64 {
    17
}

pub fn copy_task(view: &TaskStore<InMemoryStore<u64>>, next: u64) -> (out: ((), Vec<(ObjId, u64)>))
    ensures
        (out.0, out.1@) == copy_spec(view.inputs(), next),
{
    let previous = match view.read(&ObjId { id: 1 }) {
        Some(value) => value,
        None => 0,
    };
    #[cfg(reject_external_input)]
    let previous = external_input();
    let mut writes = Vec::new();
    writes.push((ObjId { id: 1 }, next));
    #[cfg(not(reject_task_output))]
    writes.push((ObjId { id: 2 }, previous));
    #[cfg(reject_task_output)]
    writes.push((ObjId { id: 2 }, 99));
    ((), writes)
}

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
    broadcast use vstd::imap::group_imap_lemmas;
    broadcast use vstd::iset::group_iset_lemmas;
    broadcast use vstd::seq::group_seq_axioms;

    let x = ObjId { id: 1 };
    let y = ObjId { id: 2 };
    let initial = SeqNum { value: INITIAL_VERSION };
    let (pool, store) = e2e_pool_store(2);
    let (vdc, Tracked(mut state)) = Vdc::new();
    let vdc = Arc::new(vdc);
    let ghost head = IMap::<ObjId, SeqNum>::empty().insert(x, initial).insert(y, initial);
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
    vdc.register_initial_permissions(&objects, Tracked(permits), Tracked(&mut state));
    proof {
        assert(objects@ == seq![x, y]);
        assert forall|obj: ObjId| #[trigger]
            state.auth_ids().contains_key(obj) <==> obj == x || obj == y by {}
        assert(state.auth_ids().dom() =~= ISet::<ObjId>::empty().insert(x).insert(y));
        assert(state.auth_ids()[x] == authority);
        assert(concurrent.invariants@[x].constant().1 == authority);
        assert(state.auth_ids()[y] == authority_y);
        assert(concurrent.invariants@[y].constant().1 == authority_y);
    }
    let ghost auth_ids = state.auth_ids();
    let ghost invariants = concurrent.invariants@;
    let mut handles: Vec<TaskHandle<(), u64>> = Vec::new();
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
            forall|j: int, inputs: TaskInputs<u64>, output: TaskOutput<u64, ()>|
                0 <= j < handles.len() && j < count ==> (#[trigger] handles@[j].accepts(
                    inputs,
                    output,
                )) == (output == copy_spec(inputs, j as u64)),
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
            vdc.clone(),
            spec,
            task,
            Tracked(&mut state),
            Tracked(&mut concurrent),
            DeterministicTask::new(
                move |view: &TaskStore<InMemoryStore<u64>>| -> (out: ((), Vec<(ObjId, u64)>))
                    requires
                        cfg!(not(reject_task_precondition)),
                    ensures
                        (out.0, out.1@) == copy_spec(view.inputs(), i),
                    { copy_task(view, i) },
                Ghost(
                    |inputs: TaskInputs<u64>|
                        if cfg!(reject_task_model) {
                            ((), Seq::empty())
                        } else {
                            copy_spec(inputs, i)
                        },
                ),
            ),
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
        store.clone(),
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
            state.harvested() == ISet::<ObjId>::empty(),
            state.registered() == if count == 0 {
                IMap::<ObjId, SeqNum>::empty()
            } else {
                IMap::<ObjId, SeqNum>::empty().insert(
                    x,
                    SeqNum { value: (INITIAL_VERSION + count) as u64 },
                ).insert(y, SeqNum { value: (INITIAL_VERSION + count) as u64 })
            },
            handles.len() <= log.len(),
            forall|j: int, inputs: TaskInputs<u64>, output: TaskOutput<u64, ()>|
                0 <= j < handles.len() && j < count ==> (#[trigger] handles@[j].accepts(
                    inputs,
                    output,
                )) == (output == copy_spec(inputs, j as u64)),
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
        match handle.join_with_completion() {
            Ok((value, completion)) => {
                let Tracked(done) = completion;
                proof {
                    if handles.len() < count {
                        assert((value, done.writes()) == copy_spec(
                            done.inputs(),
                            handles.len() as u64,
                        ));
                        #[cfg(reject_applied_value)]
                        assert(done.writes()[1].1 == 99);
                    }
                    state.record_completion(done);
                }
            },
            Err(_) => return false,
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
    if count == 0 {
        store.read(&x).is_none() && store.read(&y).is_none()
    } else {
        store.read(&x) == Some(count - 1) && store.read(&y) == Some(
            if count > 1 {
                count - 2
            } else {
                0
            },
        )
    }
}

} // verus!
