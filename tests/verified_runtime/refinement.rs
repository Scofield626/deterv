//! Verified loop driver: arbitrary-length two-object access chains plus an empty-footprint task.
use std::sync::Arc;

use super::runtime::DirectStore;
use crate::framework::spec::sequential::sequential_execution;
use crate::framework::spec::task::{Task, TaskOutput, TaskSemantics, TaskView};
use crate::framework::store::StoreHandle;
use crate::framework::types::*;
use crate::verified_rt::pool::no_pool_job_panics;
use crate::verified_rt::vdc::{first_seq_for_obj, obj_versions_access_set};
use crate::verified_rt::{InMemoryStore, Runtime, TaskHandle, TaskSpec, TrustedPool};
use vstd::prelude::*;

verus! {

/// Write `value` to `x` and `y` without reading.
pub struct WriteBoth {
    pub x: ObjId,
    pub y: ObjId,
    pub value: u64,
}

impl Task<u64> for WriteBoth {
    type Output = ();

    open spec fn semantics(&self) -> TaskSemantics<u64, ()> {
        |_inputs|
            TaskOutput { result: (), writes: seq![(self.x, self.value), (self.y, self.value)] }
    }

    fn run<View: TaskView<Value = u64>>(&self, view: &mut View) -> (out: ((), Vec<(ObjId, u64)>)) {
        let mut writes = Vec::new();
        writes.push((self.x, self.value));
        writes.push((self.y, self.value));
        ((), writes)
    }
}

/// Neither read nor write.
pub struct Noop;

impl Task<u64> for Noop {
    type Output = ();

    open spec fn semantics(&self) -> TaskSemantics<u64, ()> {
        |_inputs| TaskOutput { result: (), writes: Seq::empty() }
    }

    fn run<View: TaskView<Value = u64>>(&self, view: &mut View) -> (out: ((), Vec<(ObjId, u64)>)) {
        ((), Vec::new())
    }
}

/// Construction only; carries no history, execution, or completion claims.
#[verifier::external_body]
fn e2e_pool_store(workers: usize) -> (TrustedPool, Arc<DirectStore>) {
    (TrustedPool::new(workers), Arc::new(StoreHandle::new(InMemoryStore::new())))
}

pub fn run_refinement_e2e() -> bool
    requires
        no_pool_job_panics(),
{
    let (pool, store) = e2e_pool_store(1);
    let mut rt = Runtime::new(pool, store, &Vec::new());
    let (results, _) = rt.finish::<()>(Vec::new(), Vec::new());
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
    let (pool, store) = e2e_pool_store(2);
    let mut objects = Vec::new();
    objects.push(x);
    objects.push(y);
    let mut rt = Runtime::new(pool, store, &objects);
    proof {
        assert(objects@ == seq![x, y]);
        assert forall|obj: ObjId| #[trigger]
            rt.state().auth_ids().contains_key(obj) <==> obj == x || obj == y by {
            if obj == y {
                assert(objects@[1] == obj);
            }
        }
        assert(rt.state().auth_ids().dom() =~= ISet::<ObjId>::empty().insert(x).insert(y));
    }
    let mut handles: Vec<TaskHandle<()>> = Vec::new();
    let mut i = 0u64;
    while i < count
        invariant
            i <= count,
            count < MAX_VERSION - INITIAL_VERSION,
            rt.wf(),
            !rt.state().is_closed(),
            rt.state().completed() == ISet::<TaskId>::empty(),
            rt.state().auth_ids().dom() == ISet::<ObjId>::empty().insert(x).insert(y),
            rt.state().log().len() == i,
            handles.len() == i,
            rt.state().registered() == if i == 0 {
                IMap::<ObjId, SeqNum>::empty()
            } else {
                IMap::<ObjId, SeqNum>::empty().insert(
                    x,
                    SeqNum { value: (INITIAL_VERSION + i) as u64 },
                ).insert(y, SeqNum { value: (INITIAL_VERSION + i) as u64 })
            },
            forall|j: int|
                0 <= j < handles.len() ==> (#[trigger] handles@[j]).wf() && handles@[j].task_id()
                    == rt.state().log()[j].task_id && rt.state().registered_outputs(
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

        let task = match rt.next_task_id() {
            Some(task) => task,
            None => return false,
        };
        let handle = rt.spawn(spec, task, WriteBoth { x, y, value: i });
        proof {
            assert(rt.state().registered() =~= IMap::<ObjId, SeqNum>::empty().insert(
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
    let task = match rt.next_task_id() {
        Some(task) => task,
        None => return false,
    };
    let empty_handle = rt.spawn(empty, task, Noop);
    handles.push(empty_handle);
    let ghost log = rt.state().log();
    let ghost registered = rt.state().registered();
    let mut terminals = Vec::new();
    if count > 0 {
        let terminal = SeqNum { value: INITIAL_VERSION + count };
        terminals.push((x, terminal));
        terminals.push((y, terminal));
    }
    // `finish` joins every task, collects every terminal permit, and applies `VdcState::finish`.
    proof {
        assert forall|obj: ObjId| #[trigger] registered.contains_key(obj) implies exists|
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
    let (results, Tracked(permits)) = rt.finish(handles, terminals);
    proof {
        assert(results.len() == count + 1);
        assert(rt.state().final_state(permits) == sequential_execution(log));
    }
    true
}

} // verus!
