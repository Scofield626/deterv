//! Verified task lifecycle with async dependency waits on worker-local executors.
//!
//! - `spec.rs`: registration well-formedness and object-authority specifications
//! - `completion.rs`: application evidence and successor publication
//! - `spawn.rs`: registration and the worker lifecycle
#![warn(unsafe_code)]
use std::sync::Arc;

use super::pool::{no_pool_job_panics, PoolHandle};
use super::spec::TerminalPermits;
use super::vdc::{input_versions, lemma_version_step, version_after, Vdc, VdcState, VdcView};
use crate::framework::spec::task::TaskSemantics;
use crate::framework::store::{CommitStore, ReadWrite, StoreHandle};
use crate::framework::types::*;
use vstd::imap::IMap;
use vstd::prelude::*;

mod completion;
mod spawn;
mod spec;

pub use completion::TaskCompletion;
pub(super) use spawn::{spawn_task_impl, Spawned};
pub use spec::{committed, spawn_requires};

verus! {

#[verifier::reject_recursive_types(S)]
#[verifier::reject_recursive_types(R)]
pub struct TaskHandle<S: CommitStore, R> {
    handle: PoolHandle<(R, Tracked<TaskCompletion>)>,
    task_id: Ghost<TaskId>,
    /// The task's successor cells, whose receipts its completion carries.
    outputs: Ghost<IMap<ObjKey, InstanceId>>,
    /// The task's specification, and the store, authorities, and versions its worker reads.
    task: Ghost<TaskSemantics<S::Value, R>>,
    store: Ghost<Arc<StoreHandle<S, ReadWrite>>>,
    auth_ids: Ghost<IMap<ObjId, AuthorityId>>,
    versions: Ghost<IMap<ObjId, SeqNum>>,
}

impl<S: CommitStore, R> TaskHandle<S, R> {
    pub closed spec fn task_id(&self) -> TaskId {
        self.task_id@
    }

    pub closed spec fn outputs(&self) -> IMap<ObjKey, InstanceId> {
        self.outputs@
    }

    pub closed spec fn task(&self) -> TaskSemantics<S::Value, R> {
        self.task@
    }

    pub closed spec fn store(&self) -> StoreHandle<S, ReadWrite> {
        *self.store@
    }

    pub closed spec fn auth_ids(&self) -> IMap<ObjId, AuthorityId> {
        self.auth_ids@
    }

    /// The version of each declared object that the task reads.
    pub closed spec fn versions(&self) -> IMap<ObjId, SeqNum> {
        self.versions@
    }

    pub open spec fn inputs(&self) -> IMap<ObjId, S::Value> {
        self.store().values_at(self.auth_ids(), self.versions())
    }

    /// The task specification's result on the task's inputs.
    pub open spec fn result(&self) -> R {
        self.task()(self.inputs()).result
    }

    /// The worker's proof, which a successful join delivers.
    pub open spec fn committed(&self) -> bool {
        committed(self.store(), self.auth_ids(), self.versions(), self.task())
    }

    /// A successful join delivers the task's identity, result, and worker's proof.
    /// Successor slots are the declared objects at their next versions.
    pub closed spec fn wf(&self) -> bool {
        &&& forall|out: (R, Tracked<TaskCompletion>)| #[trigger]
            self.handle.predicate(out) ==> out.1@.task_id() == self.task_id() && out.1@.outputs()
                == self.outputs() && out.0 == self.result() && self.committed()
        &&& forall|slot: ObjKey| #[trigger]
            self.outputs().contains_key(slot) <==> self.versions().contains_key(slot.0) && slot.1
                == self.versions()[slot.0].next_spec()
        &&& forall|obj: ObjId| #[trigger]
            self.versions().contains_key(obj) ==> self.versions()[obj].can_advance()
                && self.auth_ids().contains_key(obj)
    }

    /// A registered task's versions are its objects' versions before it in the log.
    pub(crate) proof fn lemma_input_versions(&self, state: VdcState, p: int)
        requires
            self.wf(),
            state.wf(),
            0 <= p < state.log().len(),
            state.log()[p].task_id == self.task_id(),
            state.registered_outputs(self.task_id(), self.outputs()),
        ensures
            self.versions() == input_versions(state.log(), p),
            self.versions().dom().subset_of(self.auth_ids().dom()),
    {
        let log = state.log();
        // Registration and the handle name the same successor slots.
        assert forall|obj: ObjId| #[trigger]
            self.versions().contains_key(obj) <==> log[p].access_set.contains(obj) by {
            if self.versions().contains_key(obj) {
                assert(self.outputs().contains_key((obj, self.versions()[obj].next_spec())));
            }
            if log[p].access_set.contains(obj) {
                assert(self.outputs().contains_key((obj, version_after(log, p + 1, obj))));
            }
        }
        assert forall|obj: ObjId| #[trigger]
            self.versions().contains_key(obj) implies self.versions()[obj] == version_after(
            log,
            p,
            obj,
        ) by {
            assert(self.outputs().contains_key((obj, version_after(log, p + 1, obj))));
            lemma_version_step(log, p, obj);
        }
        assert(self.versions() =~= input_versions(log, p));
    }

    fn join_with_completion(self) -> (result: Result<(R, Tracked<TaskCompletion>), String>)
        requires
            self.wf(),
        ensures
            no_pool_job_panics() ==> result is Ok,
            match result {
                Ok(out) => out.1@.task_id() == self.task_id() && out.1@.outputs() == self.outputs()
                    && out.0 == self.result() && self.committed(),
                Err(_) => true,
            },
    {
        self.handle.join()
    }

    /// Retain successful completion in the controller's existing proof state.
    /// Receipts for the inputs show that each producer published first.
    pub(crate) fn join_with_state(self, Tracked(state): Tracked<&mut VdcState>) -> (result:
        Result<R, String>)
        requires
            self.wf(),
            old(state).wf(),
            old(state).registered_outputs(self.task_id(), self.outputs()),
            old(state).inputs_published(self.task_id()),
        ensures
            no_pool_job_panics() ==> result is Ok,
            result is Ok ==> self.committed(),
            state.wf(),
            state@ == (VdcView { completed: state@.completed, ..old(state)@ }),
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
}

/// Collect one object's final permit after the controller closes.
/// The recorded receipt proves publication, so the take does not wait.
/// The controller's recorded authority identity binds the permit to this run.
pub(crate) fn collect_terminal_permit(
    vdc: &mut Vdc,
    obj: ObjId,
    Ghost(terminal): Ghost<SeqNum>,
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
        vdc_state@ == (VdcView {
            claimed_terminal_objects: old(vdc_state)@.claimed_terminal_objects.insert(obj),
            ..old(vdc_state)@
        }),
        vdc_state.receipt_slots() == old(vdc_state).receipt_slots(),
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
        Ghost(terminal),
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
