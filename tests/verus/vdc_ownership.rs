#[path = "../../framework/mod.rs"]
pub mod framework;
#[path = "../../verified_rt/mod.rs"]
pub mod verified_rt;

use framework::spec::runtime::DeterministicRuntime;
use framework::spec::task::{Task, TaskOutput, TaskView};
use framework::store::CommitStore;
use framework::types::*;
use verified_rt::{Runtime, TaskSpec};
use vstd::prelude::*;

verus! {

/// Neither read nor write.
pub struct Noop;

impl<V> Task<V> for Noop {
    type Output = ();

    open spec fn semantics(&self, state: IMap<ObjId, V>) -> TaskOutput<V, ()> {
        TaskOutput { result: (), writes: Seq::empty() }
    }

    fn run<View: TaskView<V>>(&self, view: &mut View) -> (out: ((), Vec<(ObjId, V)>)) {
        ((), Vec::new())
    }
}

pub fn allocation<S: CommitStore + 'static>(rt: &mut Runtime<S, Noop>)
    requires
        old(rt).wf(),
        !old(rt).state().is_closed(),
{
    let ghost before = rt.state().allocated_task_ids();
    if let Some(task) = rt.next_task_id() {
        proof {
            assert(!before.contains(task.id()));
            assert(rt.state().allocated_task_ids().contains(task.id()));
            #[cfg(reject_contradiction)]
            assert(false);
        }
    }
}

/// `finish` closes registration once; a closed run allocates no task IDs.
pub fn close_once<S: CommitStore + 'static>(rt: &mut Runtime<S, Noop>)
    requires
        old(rt).wf(),
{
    let _ = rt.finish();
    #[cfg(reject_double_close)]
    let _ = rt.finish();
    #[cfg(reject_closed_allocation)]
    let _ = rt.next_task_id();
}

/// Register a task that accesses `obj` at its initial version and writes nothing.
fn spawn_first_access<S: CommitStore + 'static>(rt: &mut Runtime<S, Noop>, obj: ObjId) -> (ok: bool)
    requires
        old(rt).wf(),
        !old(rt).state().is_closed(),
        !old(rt).state().registered().contains_key(obj),
        old(rt).state().auth_ids().contains_key(obj),
    ensures
        final(rt).wf(),
        !final(rt).state().is_closed(),
        final(rt).state().auth_ids() == old(rt).state().auth_ids(),
        ok ==> final(rt).state().registered().contains_key(obj)
            && final(rt).state().registered()[obj].value == INITIAL_VERSION + 1,
{
    let mut slots = Vec::new();
    slots.push((obj, SeqNum { value: INITIAL_VERSION }));
    let spec = match TaskSpec::try_new(slots) {
        Some(spec) => spec,
        None => return false,
    };
    let task = match rt.next_task_id() {
        Some(task) => task,
        None => return false,
    };
    assert(spec.view()[0].0 == obj);
    rt.spawn(spec, task, Noop);
    true
}

/// An object's initial permit serves only its first registered access.
pub fn first_access_once<S: CommitStore + 'static>(rt: &mut Runtime<S, Noop>, obj: ObjId)
    requires
        old(rt).wf(),
        !old(rt).state().is_closed(),
        !old(rt).state().registered().contains_key(obj),
        old(rt).state().auth_ids().contains_key(obj),
{
    if spawn_first_access(rt, obj) {
        // A second task at the initial version must fail at the spawn precondition.
        #[cfg(reject_repeated_first_access)]
        {
            let mut slots = Vec::new();
            slots.push((obj, SeqNum { value: INITIAL_VERSION }));
            if let (Some(spec), Some(task)) = (TaskSpec::try_new(slots), rt.next_task_id()) {
                rt.spawn(spec, task, Noop);
            }
        }
    }
}

} // verus!
