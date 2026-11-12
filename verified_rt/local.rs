#![verifier::deprecated_postcondition_mut_ref_style(false)]
//! Sequential allocation of task dependencies in one shared store.
use super::deterrt::{DeterRt, DeterRtModel, PreparedTask};
use super::spec::{agrees, Authorities};
use super::vdc::{registered_task, spawn_requires, TaskSpec, VTaskId, Vdc, VdcState, VdcView};
use crate::framework::spec::sequential::Transaction;
use crate::framework::store::{holds_initial, CommitStore, ReadWrite, StoreHandle};
use crate::framework::types::*;
use std::sync::Arc;
use vstd::prelude::*;

verus! {

/// The local backend owns the sequential registration history; workers retain only their cells.
#[verifier::reject_recursive_types(S)]
pub struct Local<S: CommitStore> {
    pub(super) store: Arc<StoreHandle<S, ReadWrite>>,
    pub(super) vdc: Vdc,
    pub(super) state: Tracked<VdcState>,
    pub(super) authorities: Tracked<Authorities>,
}

impl<S: CommitStore> Local<S> {
    pub open(super) spec fn state(&self) -> VdcState {
        self.state@
    }

    pub open(super) spec fn agrees(&self) -> bool {
        &&& agrees(self.vdc, self.state@, self.authorities@)
        &&& self.vdc.cells_match(self.state@, self.store.id())
    }

    pub fn new(store: Arc<StoreHandle<S, ReadWrite>>, objects: &Vec<ObjId>) -> (local: Self)
        requires
            holds_initial(store.id()),
        ensures
            local.wf(),
            local.store_view() == *store,
            local.state().log() == Seq::<Transaction>::empty(),
            local.state().registered() == IMap::<ObjId, SeqNum>::empty(),
            local.state().completed() == ISet::<TaskId>::empty(),
            forall|obj: ObjId| #[trigger]
                local.state().auth_ids().contains_key(obj) <==> objects@.contains(obj),
    {
        let (vdc, Tracked(mut state)) = Vdc::with_capacity(objects.len());
        let tracked (authorities, permits) = Authorities::new(objects@.to_set().to_iset());
        proof {
            state.record_initial_permits(permits);
        }
        Local { store, vdc, state: Tracked(state), authorities: Tracked(authorities) }
    }

    pub fn next_task_id(&mut self) -> (task: Option<VTaskId>)
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
            final(self).store_view() == old(self).store_view(),
            final(self).state()@ == (VdcView {
                allocated_task_ids: final(self).state()@.allocated_task_ids,
                ..old(self).state()@
            }),
            match task {
                Some(task) => !old(self).state().allocated_task_ids().contains(task.id())
                    && final(self).state().allocated_task_ids() == old(
                    self,
                ).state().allocated_task_ids().insert(task.id()),
                None => final(self).state().allocated_task_ids() == old(
                    self,
                ).state().allocated_task_ids(),
            },
    {
        self.vdc.next_task_id(Tracked(self.state.borrow_mut()))
    }
}

impl<S: CommitStore> DeterRtModel<S> for Local<S> {
    type Request = VTaskId;

    open spec fn wf(&self) -> bool {
        &&& self.state().wf()
        &&& !self.state().is_closed()
        &&& self.agrees()
    }

    open(super) spec fn store_view(&self) -> StoreHandle<S, ReadWrite> {
        *self.store
    }

    open spec fn auth_ids(&self) -> IMap<ObjId, AuthorityId> {
        self.state().auth_ids()
    }

    open spec fn task_id(request: VTaskId) -> TaskId {
        request.id()
    }

    open spec fn accepts(&self, spec: TaskSpec, request: VTaskId) -> bool {
        spawn_requires(self.state(), request.id(), spec.view())
    }
}

impl<S: CommitStore> DeterRt<S> for Local<S> {
    fn prepare(&mut self, spec: TaskSpec, request: VTaskId) -> (prepared: Option<PreparedTask<S>>)
        ensures
            prepared is Some,
            registered_task(old(self).state(), final(self).state(), request.id(), spec.view()),
            final(self).state().registered_outputs(request.id(), prepared->Some_0.outputs()),
    {
        let task_id = request.get_id();
        let ghost auth_ids = self.state().auth_ids();
        let ghost ids = self.state().cells();
        let cells = self.vdc.register_task(
            request,
            &spec,
            Tracked(self.state.borrow_mut()),
            Ghost(self.store.id()),
        );
        Some(
            PreparedTask::new(
                self.store.clone(),
                task_id,
                spec,
                cells,
                Tracked(self.authorities.borrow()),
                Ghost(auth_ids),
                Ghost(ids),
            ),
        )
    }
}

} // verus!
