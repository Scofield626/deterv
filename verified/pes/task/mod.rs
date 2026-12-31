//! Verified task lifecycle with async dependency waits on worker-local executors.
//!
//! - `spec.rs`: successor slots and the worker's committed-writes contract
//! - `completion.rs`: application evidence and successor publication
//! - `spawn.rs`: registration and the worker lifecycle
#![warn(unsafe_code)]
use std::sync::Arc;

use super::vdc::{
    declared_versions, input_versions, task_spec_well_formed, version_after, VdcState, VdcView,
};
use crate::framework::proof::sequential::lemma_access_count_take;
use crate::framework::spec::runtime::pool_ok;
use crate::framework::spec::task::Task;
use crate::framework::store::{CommitStore, ReadWrite, StoreHandle};
use crate::framework::types::*;
use crate::verified::pool::PoolHandle;
use vstd::imap::IMap;
use vstd::prelude::*;

mod completion;
mod spawn;
mod spec;

pub use completion::TaskCompletion;
pub(super) use spawn::{spawn_task_impl, Spawned};
pub use spec::committed;
use spec::successor_slots;

verus! {

#[verifier::reject_recursive_types(S)]
#[verifier::reject_recursive_types(T)]
pub struct TaskHandle<S: CommitStore, T: Task<S::Value>> {
    handle: PoolHandle<(T::Output, Tracked<TaskCompletion>)>,
    task_id: Ghost<TaskId>,
    /// The task's successor cells, whose receipts its completion carries.
    outputs: Ghost<IMap<ObjKey, InstanceId>>,
    /// The task, and the store, authorities, and versions its worker reads.
    task: Ghost<T>,
    store: Ghost<Arc<StoreHandle<S, ReadWrite>>>,
    auth_ids: Ghost<IMap<ObjId, AuthorityId>>,
    accesses: Ghost<Seq<ObjKey>>,
}

impl<S: CommitStore, T: Task<S::Value>> TaskHandle<S, T> {
    pub closed spec fn task_id(&self) -> TaskId {
        self.task_id@
    }

    pub closed spec fn outputs(&self) -> IMap<ObjKey, InstanceId> {
        self.outputs@
    }

    pub closed spec fn task(&self) -> T {
        self.task@
    }

    pub closed spec fn store(&self) -> StoreHandle<S, ReadWrite> {
        *self.store@
    }

    pub closed spec fn auth_ids(&self) -> IMap<ObjId, AuthorityId> {
        self.auth_ids@
    }

    /// Input order shared by registration, acquisition and publication.
    pub closed spec fn accesses(&self) -> Seq<ObjKey> {
        self.accesses@
    }

    /// The version of each declared object that the task reads.
    pub open spec fn versions(&self) -> IMap<ObjId, SeqNum> {
        declared_versions(self.accesses())
    }

    pub open spec fn inputs(&self) -> IMap<ObjId, S::Value> {
        self.store().values_at(self.auth_ids(), self.versions())
    }

    /// The task's result on its inputs.
    pub open spec fn result(&self) -> T::Output {
        self.task().semantics(self.inputs()).result
    }

    /// The worker's proof, which a successful join delivers.
    pub open spec fn committed(&self) -> bool {
        committed(
            self.store(),
            self.auth_ids(),
            self.versions(),
            |state| self.task().semantics(state),
        )
    }

    /// A successful join delivers the task's identity, result, and worker's proof.
    pub closed spec fn wf(&self) -> bool {
        &&& forall|out: (T::Output, Tracked<TaskCompletion>)| #[trigger]
            self.handle.predicate(out) ==> out.1@.task_id() == self.task_id() && out.1@.outputs()
                == self.outputs() && out.0 == self.result() && self.committed()
        &&& task_spec_well_formed(self.accesses())
        &&& successor_slots(self.outputs(), self.versions(), self.auth_ids())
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
            task_spec_well_formed(self.accesses()),
            self.versions() == input_versions(state.log(), p),
            self.versions().dom().subset_of(self.auth_ids().dom()),
    {
        let log = state.log();
        assert(log.take(p + 1).drop_last() =~= log.take(p));
        // Registration and the handle name the same successor slots.
        assert forall|obj: ObjId|
            #![trigger self.versions().contains_key(obj)]
            self.versions().get(obj) == input_versions(log, p).get(obj) by {
            if self.versions().contains_key(obj) {
                assert(self.outputs().contains_key((obj, self.versions()[obj].next_spec())));
                lemma_access_count_take(log, p + 1, obj);
            }
            if log[p].access_set.contains(obj) {
                assert(self.outputs().contains_key((obj, version_after(log, p + 1, obj))));
            }
        }
    }

    /// Retain successful completion in the controller's existing proof state.
    /// Receipts for the inputs show that each producer published first.
    pub(crate) fn join_with_state(self, Tracked(state): Tracked<&mut VdcState>) -> (result: Result<
        T::Output,
        String,
    >)
        requires
            self.wf(),
            old(state).wf(),
            old(state).registered_outputs(self.task_id(), self.outputs()),
            old(state).inputs_published(self.task_id()),
        ensures
            pool_ok() ==> result is Ok,
            result is Ok ==> self.committed(),
            state.wf(),
            state@ == (VdcView { completed: state@.completed, ..old(state)@ }),
            state.completed() == match result {
                Ok(_) => old(state).completed().insert(self.task_id()),
                Err(_) => old(state).completed(),
            },
            result is Ok ==> result->Ok_0 == self.result(),
    {
        let (value, Tracked(done)) = self.handle.join()?;
        proof {
            state.record_completion(done);
        }
        Ok(value)
    }
}

} // verus!
