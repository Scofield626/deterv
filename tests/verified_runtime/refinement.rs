//! Verified loop driver: arbitrary-length two-object access chains plus an empty-footprint task.
use std::sync::Arc;

use super::runtime::DirectStore;
use crate::framework::spec::runtime::DeterministicRuntime;
use crate::framework::spec::sequential::sequential_execution;
use crate::framework::spec::task::{Task, TaskOutput, TaskView};
use crate::framework::store::StoreHandle;
use crate::framework::types::*;
use crate::verified_rt::vdc::{first_seq_for_obj, obj_versions_access_set};
use crate::verified_rt::{InMemoryStore, Runtime, TaskSpec, TrustedPool};
use vstd::prelude::*;

verus! {

/// Write `value` to `x` and `y` without reading, or neither read nor write.
pub enum Step {
    WriteBoth { x: ObjId, y: ObjId, value: u64 },
    Noop,
}

impl Task<u64> for Step {
    type Output = ();

    open spec fn semantics(&self, state: IMap<ObjId, u64>) -> TaskOutput<u64, ()> {
        TaskOutput {
            result: (),
            writes: match self {
                Step::WriteBoth { x, y, value } => seq![(*x, *value), (*y, *value)],
                Step::Noop => seq![],
            },
        }
    }

    fn run<View: TaskView<u64>>(&self, view: &mut View) -> (out: ((), Vec<(ObjId, u64)>)) {
        let mut writes = Vec::new();
        if let Step::WriteBoth { x, y, value } = self {
            writes.push((*x, *value));
            writes.push((*y, *value));
        }
        ((), writes)
    }
}

/// Construction only; carries no history, execution, or completion claims.
#[verifier::external_body]
fn e2e_pool_store(workers: usize) -> (TrustedPool, Arc<DirectStore>) {
    (TrustedPool::new(workers), Arc::new(StoreHandle::new(InMemoryStore::new())))
}

pub fn run_refinement_e2e() -> bool {
    let (pool, store) = e2e_pool_store(1);
    let mut rt = Runtime::<InMemoryStore<u64>, Step>::new(pool, store, Vec::new());
    let results = rt.finish();
    results.len() == 0 && run_refinement_chain(3) && run_refinement_chain(0)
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
    let (pool, store) = e2e_pool_store(2);
    let mut objects = Vec::new();
    objects.push(x);
    objects.push(y);
    let ghost listed = objects@;
    assert(listed == seq![x, y]);
    let mut rt = Runtime::<InMemoryStore<u64>, Step>::new(pool, store, objects);
    proof {
        assert forall|obj: ObjId| #[trigger]
            rt.state().auth_ids().contains_key(obj) <==> obj == x || obj == y by {
            if obj == y {
                assert(listed[1] == obj);
            }
        }
        assert(rt.state().auth_ids().dom() =~= ISet::<ObjId>::empty().insert(x).insert(y));
    }
    let mut i = 0u64;
    while i < count
        invariant
            i <= count,
            count < MAX_VERSION - INITIAL_VERSION,
            rt.wf(),
            rt.state().completed() == ISet::<TaskId>::empty(),
            rt.state().auth_ids().dom() == ISet::<ObjId>::empty().insert(x).insert(y),
            rt.state().log().len() == i,
            rt.state().registered() == if i == 0 {
                IMap::<ObjId, SeqNum>::empty()
            } else {
                IMap::<ObjId, SeqNum>::empty().insert(
                    x,
                    SeqNum { value: (INITIAL_VERSION + i) as u64 },
                ).insert(y, SeqNum { value: (INITIAL_VERSION + i) as u64 })
            },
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
        rt.spawn(spec, task, Step::WriteBoth { x, y, value: i });
        proof {
            assert(rt.state().registered() =~= IMap::<ObjId, SeqNum>::empty().insert(
                x,
                SeqNum { value: (INITIAL_VERSION + i + 1) as u64 },
            ).insert(y, SeqNum { value: (INITIAL_VERSION + i + 1) as u64 }));
        }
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
    rt.spawn(empty, task, Step::Noop);
    let ghost log = rt.state().log();
    // `finish` joins every task, collects every terminal permit, and applies `VdcState::finish`.
    let _ = rt.finish();
    assert(rt.state().final_state(rt.terminal_permits()) == sequential_execution(log));
    true
}

} // verus!
