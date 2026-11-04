#[path = "../../framework/mod.rs"]
pub mod framework;
#[path = "../../verified_rt/mod.rs"]
pub mod verified_rt;

use framework::spec::task::TaskOutput;
use framework::store::{CommitStore, TaskStore};
use framework::types::*;
use verified_rt::pool::no_pool_job_panics;
use verified_rt::{Runtime, TaskHandle, TaskSpec};
use vstd::prelude::*;

verus! {

pub fn allocation<S: CommitStore + 'static>(rt: &mut Runtime<S>)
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
pub fn close_once<S: CommitStore + 'static>(rt: &mut Runtime<S>)
    requires
        old(rt).wf(),
        !old(rt).state().is_closed(),
        old(rt).state().log().len() == 0,
        no_pool_job_panics(),
{
    let _ = rt.finish::<()>(Vec::new(), Vec::new());
    #[cfg(reject_double_close)]
    let _ = rt.finish::<()>(Vec::new(), Vec::new());
    #[cfg(reject_closed_allocation)]
    let _ = rt.next_task_id();
}

/// `finish` claims each terminal object once.
pub fn claim_terminal_object_once<S: CommitStore + 'static>(
    rt: &mut Runtime<S>,
    handles: Vec<TaskHandle<()>>,
    obj: ObjId,
    seq: SeqNum,
)
    requires
        old(rt).wf(),
        !old(rt).state().is_closed(),
        no_pool_job_panics(),
        handles.len() == old(rt).state().log().len(),
        forall|i: int|
            0 <= i < handles.len() ==> (#[trigger] handles@[i]).wf() && handles@[i].task_id()
                == old(rt).state().log()[i].task_id && old(rt).state().registered_outputs(
                handles@[i].task_id(),
                handles@[i].outputs(),
            ),
        old(rt).state().registered().dom() == ISet::<ObjId>::empty().insert(obj),
        old(rt).state().registered()[obj] == seq,
{
    let mut terminals = Vec::new();
    terminals.push((obj, seq));
    #[cfg(reject_double_terminal_claim)]
    terminals.push((obj, seq));
    assert(terminals@[0].0 == obj);
    let _ = rt.finish(handles, terminals);
}

/// Register a task that accesses `obj` at its initial version and writes nothing.
fn spawn_first_access<S: CommitStore + 'static>(rt: &mut Runtime<S>, obj: ObjId) -> (ok: bool)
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
    let _ = rt.spawn(
        spec,
        task,
        Ghost(
            |_inputs: IMap<ObjId, S::Value>|
                TaskOutput { result: (), writes: Seq::<(ObjId, S::Value)>::empty() },
        ),
        |_view: &TaskStore<S>| -> (out: ((), Vec<(ObjId, S::Value)>))
            ensures
                out.1@ == Seq::<(ObjId, S::Value)>::empty(),
            { ((), Vec::new()) },
    );
    true
}

/// An object's initial permit serves only its first registered access.
pub fn first_access_once<S: CommitStore + 'static>(rt: &mut Runtime<S>, obj: ObjId)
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
                let _ = rt.spawn(
                    spec,
                    task,
                    Ghost(
                        |_inputs: IMap<ObjId, S::Value>|
                            TaskOutput { result: (), writes: Seq::<(ObjId, S::Value)>::empty() },
                    ),
                    |_view: &TaskStore<S>| -> (out: ((), Vec<(ObjId, S::Value)>))
                        ensures
                            out.1@ == Seq::<(ObjId, S::Value)>::empty(),
                        { ((), Vec::new()) },
                );
            }
        }
    }
}

} // verus!
