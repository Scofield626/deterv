//! Verified task lifecycle with async dependency waits on worker-local executors.
//!
//! - `spec.rs`: registration well-formedness and object-authority specifications
//! - `completion.rs`: application evidence and successor publication
//! - `spawn.rs`: registration and the worker lifecycle
#![warn(unsafe_code)]
use std::sync::Arc;
use std::vec::Vec;

use super::pool::{no_pool_job_panics, PoolHandle, Submitted, TrustedPool};
use super::spec::{Authorities, TerminalPermits};
use super::vdc::{
    obj_versions_access_set, obj_versions_match_registered_view,
    registered_view_after_verified_rt_registration, TaskSpec, VTaskId, Vdc, VdcState,
};
use crate::framework::spec::sequential::{log_task_ids, Transaction};
use crate::framework::spec::task::TaskSemantics;
use crate::framework::store::{deterministic_body, CommitStore, ReadWrite, StoreHandle, TaskStore};
use crate::framework::types::*;
use vstd::imap::IMap;
use vstd::prelude::*;

mod completion;
mod spawn;
mod spec;

pub use completion::TaskCompletion;
use spawn::{spawn_task_impl, Spawned};
pub use spec::{authority_ids, genesis_auth_ids_agree, task_authority_handles, task_inputs};

verus! {

#[verifier::reject_recursive_types(T)]
pub struct TaskHandle<T> {
    handle: PoolHandle<(T, Tracked<TaskCompletion>)>,
    task_id: Ghost<TaskId>,
    /// The task's successor cells, whose receipts its completion carries.
    outputs: Ghost<IMap<ObjKey, InstanceId>>,
    result: Ghost<T>,
}

impl<T> TaskHandle<T> {
    pub closed spec fn task_id(&self) -> TaskId {
        self.task_id@
    }

    pub closed spec fn outputs(&self) -> IMap<ObjKey, InstanceId> {
        self.outputs@
    }

    /// The task specification's result on the task's inputs.
    pub closed spec fn result(&self) -> T {
        self.result@
    }

    pub closed spec fn wf(&self) -> bool {
        forall|out: (T, Tracked<TaskCompletion>)| #[trigger]
            self.handle.predicate(out) ==> out.1@.task_id() == self.task_id() && out.1@.outputs()
                == self.outputs() && out.0 == self.result()
    }

    pub fn join_with_completion(self) -> (result: Result<(T, Tracked<TaskCompletion>), String>)
        requires
            self.wf(),
        ensures
            no_pool_job_panics() ==> result is Ok,
            match result {
                Ok(out) => out.1@.task_id() == self.task_id() && out.1@.outputs() == self.outputs()
                    && out.0 == self.result(),
                Err(_) => true,
            },
    {
        self.handle.join()
    }

    /// Retain successful completion in the controller's existing proof state.
    /// Receipts for the inputs show that each producer published first.
    pub fn join_with_state(self, Tracked(state): Tracked<&mut VdcState>) -> (result: Result<
        T,
        String,
    >)
        requires
            self.wf(),
            old(state).wf(),
            old(state).registered_outputs(self.task_id(), self.outputs()),
            old(state).inputs_published(self.task_id()),
        ensures
            no_pool_job_panics() ==> result is Ok,
            state.wf(),
            state.cells() == old(state).cells(),
            state.is_closed() == old(state).is_closed(),
            state.claimed_terminal_objects() == old(state).claimed_terminal_objects(),
            state.registered() == old(state).registered(),
            state.log() == old(state).log(),
            state.allocated_task_ids() == old(state).allocated_task_ids(),
            state.auth_ids() == old(state).auth_ids(),
            state.completed() == match result {
                Ok(_) => old(state).completed().insert(self.task_id()),
                Err(_) => old(state).completed(),
            },
            result is Ok ==> result->Ok_0 == self.result(),
    {
        match self.join_with_completion() {
            Ok((value, completion)) => {
                let Tracked(done) = completion;
                proof {
                    state.record_completion(done);
                }
                Ok(value)
            },
            Err(error) => Err(error),
        }
    }

    /// Convenience join for callers that do not retain proof of completion.
    pub fn join(self) -> (result: Result<T, String>)
        requires
            self.wf(),
        ensures
            result is Ok ==> result->Ok_0 == self.result(),
    {
        match self.join_with_completion() {
            Ok((value, _)) => Ok(value),
            Err(error) => Err(error),
        }
    }
}

/// Register a task and enqueue its async lifecycle on a worker-local executor.
pub fn spawn_task<
    S: CommitStore + 'static,
    F: FnOnce(&TaskStore<S>) -> (T, Vec<(ObjId, S::Value)>) + Send + 'static,
    T: Send + 'static,
>(
    pool: &TrustedPool,
    store: Arc<StoreHandle<S, ReadWrite>>,
    vdc: &mut Vdc,
    task_spec: TaskSpec,
    task: VTaskId,
    Tracked(vdc_state): Tracked<&mut VdcState>,
    Tracked(authorities): Tracked<&Authorities>,
    Ghost(semantics): Ghost<TaskSemantics<S::Value, T>>,
    body: F,
) -> (result: TaskHandle<T>)
    requires
        old(vdc).cells_match(*old(vdc_state)),
        forall|view: &TaskStore<S>| body.requires((view,)),
        deterministic_body(body, semantics),
        old(vdc_state).wf(),
        !old(vdc_state).is_closed(),
        old(vdc_state).allocated_task_ids().contains(task.id()),
        !log_task_ids(old(vdc_state).log()).contains(task.id()),
        obj_versions_match_registered_view(old(vdc_state).registered(), task_spec.view()),
        forall|obj: ObjId|
            #![auto]
            obj_versions_access_set(task_spec.view()).contains(obj) && old(
                vdc_state,
            ).registered().contains_key(obj) ==> old(vdc_state).registered()[obj].value
                < MAX_VERSION,
        authorities.wf(),
        forall|obj: ObjId|
            #![auto]
            obj_versions_access_set(task_spec.view()).contains(obj)
                ==> authorities.handles.contains_key(obj),
        genesis_auth_ids_agree(*old(vdc_state), authorities.handles, task_spec.view()),
    ensures
        vdc.cells_match(*vdc_state),
        vdc.next_id() == old(vdc).next_id(),
        result.wf(),
        result.task_id() == task.id(),
        result.result() == semantics(
            task_inputs(*store, authorities.handles, task_spec.view()),
        ).result,
        vdc_state.registered_outputs(task.id(), result.outputs()),
        vdc_state.wf(),
        !vdc_state.is_closed(),
        vdc_state.allocated_task_ids() == old(vdc_state).allocated_task_ids(),
        vdc_state.completed() == old(vdc_state).completed(),
        vdc_state.auth_ids() == old(vdc_state).auth_ids(),
        vdc_state.log() == old(vdc_state).log().push(
            Transaction {
                task_id: task.id(),
                access_set: obj_versions_access_set(task_spec.view()),
            },
        ),
        registered_view_after_verified_rt_registration(
            old(vdc_state).registered(),
            vdc_state.registered(),
            task_spec.view(),
        ),
        vdc_state.keeps_outputs(*old(vdc_state)),
{
    match spawn_task_impl(
        pool,
        store,
        vdc,
        task_spec,
        task,
        Tracked(vdc_state),
        Tracked(authorities),
        Ghost(semantics),
        body,
        false,
    ) {
        Spawned::Joinable(handle) => handle,
        Spawned::Detached(_) => vstd::pervasive::unreached(),
    }
}

/// Detached variant of [`spawn_task`].
///
/// Uses the same registration and worker lifecycle without allocating a result channel.
/// Callers provide any completion accounting they need.
/// Pool shutdown drains these tasks through commit and successor publication.
pub fn spawn_task_detached<
    S: CommitStore + 'static,
    F: FnOnce(&TaskStore<S>) -> (T, Vec<(ObjId, S::Value)>) + Send + 'static,
    T: Send + 'static,
>(
    pool: &TrustedPool,
    store: Arc<StoreHandle<S, ReadWrite>>,
    vdc: &mut Vdc,
    task_spec: TaskSpec,
    task: VTaskId,
    Tracked(vdc_state): Tracked<&mut VdcState>,
    Tracked(authorities): Tracked<&Authorities>,
    Ghost(semantics): Ghost<TaskSemantics<S::Value, T>>,
    body: F,
) -> (submitted: Submitted<(T, Tracked<TaskCompletion>)>)
    requires
        old(vdc).cells_match(*old(vdc_state)),
        forall|view: &TaskStore<S>| body.requires((view,)),
        deterministic_body(body, semantics),
        old(vdc_state).wf(),
        !old(vdc_state).is_closed(),
        old(vdc_state).allocated_task_ids().contains(task.id()),
        !log_task_ids(old(vdc_state).log()).contains(task.id()),
        obj_versions_match_registered_view(old(vdc_state).registered(), task_spec.view()),
        forall|obj: ObjId|
            #![auto]
            obj_versions_access_set(task_spec.view()).contains(obj) && old(
                vdc_state,
            ).registered().contains_key(obj) ==> old(vdc_state).registered()[obj].value
                < MAX_VERSION,
        authorities.wf(),
        forall|obj: ObjId|
            #![auto]
            obj_versions_access_set(task_spec.view()).contains(obj)
                ==> authorities.handles.contains_key(obj),
        genesis_auth_ids_agree(*old(vdc_state), authorities.handles, task_spec.view()),
    ensures
        vdc.cells_match(*vdc_state),
        vdc.next_id() == old(vdc).next_id(),
        vdc_state.wf(),
        !vdc_state.is_closed(),
        vdc_state.allocated_task_ids() == old(vdc_state).allocated_task_ids(),
        vdc_state.completed() == old(vdc_state).completed(),
        vdc_state.auth_ids() == old(vdc_state).auth_ids(),
        vdc_state.log() == old(vdc_state).log().push(
            Transaction {
                task_id: task.id(),
                access_set: obj_versions_access_set(task_spec.view()),
            },
        ),
        registered_view_after_verified_rt_registration(
            old(vdc_state).registered(),
            vdc_state.registered(),
            task_spec.view(),
        ),
        vdc_state.keeps_outputs(*old(vdc_state)),
        // The pool accepted this task's worker.
        forall|out: (T, Tracked<TaskCompletion>)| #[trigger]
            submitted.predicate(out) ==> out.1@.task_id() == task.id(),
{
    match spawn_task_impl(
        pool,
        store,
        vdc,
        task_spec,
        task,
        Tracked(vdc_state),
        Tracked(authorities),
        Ghost(semantics),
        body,
        true,
    ) {
        Spawned::Detached(submitted) => submitted,
        Spawned::Joinable(_) => vstd::pervasive::unreached(),
    }
}

/// Collect one object's final permit after the controller closes.
/// The recorded receipt proves publication, so the take does not wait.
/// The controller's recorded authority identity binds the permit to this run.
pub fn collect_terminal_permit(
    vdc: &mut Vdc,
    obj: ObjId,
    terminal: SeqNum,
    Tracked(vdc_state): Tracked<&mut VdcState>,
    Tracked(terminal_permits): Tracked<&mut TerminalPermits>,
)
    requires
        old(vdc).cells_match(*old(vdc_state)),
        old(vdc_state).wf(),
        old(vdc_state).is_closed(),
        !old(vdc_state).claimed_terminal_objects().contains(obj),
        old(vdc_state).registered().contains_key(obj),
        old(vdc_state).registered()[obj] == terminal,
        old(vdc_state).auth_ids().contains_key(obj),
        old(vdc_state).terminal_matches(*old(terminal_permits)),
        old(vdc_state).receipt_slots().contains((obj, terminal)),
    ensures
        vdc.cells_match(*vdc_state),
        vdc.next_id() == old(vdc).next_id(),
        vdc_state.wf(),
        vdc_state.is_closed(),
        vdc_state.registered() == old(vdc_state).registered(),
        vdc_state.log() == old(vdc_state).log(),
        vdc_state.allocated_task_ids() == old(vdc_state).allocated_task_ids(),
        vdc_state.completed() == old(vdc_state).completed(),
        vdc_state.auth_ids() == old(vdc_state).auth_ids(),
        vdc_state.cells() == old(vdc_state).cells(),
        vdc_state.receipt_slots() == old(vdc_state).receipt_slots(),
        vdc_state.claimed_terminal_objects() == old(vdc_state).claimed_terminal_objects().insert(
            obj,
        ),
        vdc_state.terminal_matches(*terminal_permits),
        terminal_permits.permits == old(terminal_permits).permits.insert(
            obj,
            terminal_permits.permits[obj],
        ),
        terminal_permits.permits[obj].version() == terminal,
{
    let ghost auth_ids = vdc_state.auth_ids();
    let (cell, take_cap) = vdc.take_terminal_cell(
        obj,
        terminal,
        Ghost(auth_ids),
        Tracked(vdc_state),
    );
    let tracked receipt = vdc_state.tracked_receipt((obj, terminal));
    let Tracked(permit) = cell.take_published(take_cap, Tracked(receipt.published()));
    proof {
        terminal_permits.permits.tracked_insert(obj, permit);
        assert forall|o: ObjId| #[trigger] terminal_permits.permits.contains_key(o) implies {
            &&& terminal_permits.permits[o].wf()
            &&& terminal_permits.permits[o].obj == o
            &&& vdc_state.registered().contains_key(o)
            &&& vdc_state.auth_ids().contains_key(o)
            &&& terminal_permits.permits[o].auth_id == vdc_state.auth_ids()[o]
            &&& terminal_permits.permits[o].version() == vdc_state.registered()[o]
        } by {
            if o != obj {
                assert(old(terminal_permits).permits.contains_key(o));
            }
        }
        assert(terminal_permits.permits.dom() =~= vdc_state.claimed_terminal_objects());
    }
}

} // verus!
