#![verifier::deprecated_postcondition_mut_ref_style(false)]
//! Runtime-dependent allocation, followed by one shared pessimistic worker.
//! A prepared task owns its exact predecessor and successor endpoints. Allocation may request
//! remote inputs, but the worker always waits on local cells before reading its store.
use super::authority_cell::cell_ids;
use super::pool::{Submitted, TrustedPool};
use super::task::{
    collect_authority_handles, spawn_prepared_impl, Spawned, TaskCompletion, TaskHandle,
};
use super::vdc::{declared_versions, TaskCells, TaskSpec};
use super::Authorities;
use crate::framework::permissions::ObjInvariant;
use crate::framework::spec::task::Task;
use crate::framework::store::{objs_of, CommitStore, ReadWrite, StoreHandle};
use crate::framework::types::*;
use std::sync::Arc;
use vstd::prelude::*;

verus! {

/// A backend's admission state. Task execution semantics are fixed by `PreparedTask` and `Task`.
pub trait DeterRtModel<S: CommitStore>: Sized {
    type Request;

    spec fn wf(&self) -> bool;

    spec fn store_view(&self) -> StoreHandle<S, ReadWrite>;

    spec fn auth_ids(&self) -> IMap<ObjId, AuthorityId>;

    spec fn task_id(request: Self::Request) -> TaskId;

    spec fn accepts(&self, spec: TaskSpec, request: Self::Request) -> bool;
}

/// Allocate the dependencies of an assigned task on this store.
///
/// The local implementation registers against its ordered history. The remote implementation
/// claims a proxy's cells and requests missing inputs. Both return the same owned endpoints;
/// neither implementation supplies its own task execution or commit algorithm.
pub trait DeterRt<S: CommitStore>: DeterRtModel<S> {
    /// Allocate without submitting a worker. A refusal may retain earlier claims; it does not
    /// promise rollback. Consume the returned task with `spawn` or `spawn_detached` to run it.
    fn prepare(&mut self, spec: TaskSpec, request: Self::Request) -> (prepared: Option<
        PreparedTask<S>,
    >)
        requires
            old(self).wf(),
            old(self).accepts(spec, request),
        ensures
            final(self).wf(),
            final(self).store_view() == old(self).store_view(),
            final(self).auth_ids() == old(self).auth_ids(),
            prepared matches Some(p) ==> p.wf() && p.task_id() == Self::task_id(request)
                && p.inputs() == spec.view() && p.store_view() == old(self).store_view()
                && p.auth_ids() == old(self).auth_ids(),
    ;
}

/// Prepare and submit a task through either backend. This ordinary generic function keeps the
/// execution algorithm shared without relying on generic trait defaults in the pinned Verus.
pub fn spawn<S, B, T>(
    backend: &mut B,
    pool: &TrustedPool,
    spec: TaskSpec,
    request: B::Request,
    task: T,
) -> (handle: Option<TaskHandle<S, T>>) where
    S: CommitStore + 'static,
    B: DeterRt<S>,
    T: Task<S::Value> + Send + 'static,
    T::Output: Send + 'static,

    requires
        old(backend).wf(),
        old(backend).accepts(spec, request),
    ensures
        final(backend).wf(),
        final(backend).store_view() == old(backend).store_view(),
        final(backend).auth_ids() == old(backend).auth_ids(),
        handle matches Some(h) ==> h.wf() && h.task_id() == B::task_id(request) && h.task() == task
            && h.versions() == declared_versions(spec.view()) && h.store() == old(
            backend,
        ).store_view() && h.auth_ids() == old(backend).auth_ids(),
{
    let prepared = backend.prepare(spec, request)?;
    Some(prepared.spawn(pool, task))
}

/// One task's store and allocated endpoints, before any worker has been submitted.
/// Fields are private outside the implementation, so allocation cannot fabricate a completion.
#[must_use = "Dropping a prepared task abandons its claimed dependencies"]
#[verifier::reject_recursive_types(S)]
pub struct PreparedTask<S: CommitStore> {
    pub(crate) store: Arc<StoreHandle<S, ReadWrite>>,
    pub(crate) task_id: TaskId,
    pub(crate) spec: TaskSpec,
    pub(crate) cells: TaskCells,
    pub(crate) authorities: Tracked<Seq<Arc<ObjInvariant>>>,
    pub(crate) auth_ids: Ghost<IMap<ObjId, AuthorityId>>,
    pub(crate) ids: Ghost<IMap<ObjKey, InstanceId>>,
}

impl<S: CommitStore> PreparedTask<S> {
    pub open(crate) spec fn store_view(&self) -> StoreHandle<S, ReadWrite> {
        *self.store
    }

    pub open(crate) spec fn task_id(&self) -> TaskId {
        self.task_id
    }

    pub open(crate) spec fn inputs(&self) -> Seq<ObjKey> {
        self.spec.view()
    }

    pub open(crate) spec fn auth_ids(&self) -> IMap<ObjId, AuthorityId> {
        self.auth_ids@
    }

    pub open(crate) spec fn outputs(&self) -> IMap<ObjKey, InstanceId> {
        cell_ids(self.cells.next_cells@)
    }

    /// The exact precondition of the shared worker, including initial permits and cell identity.
    pub open(crate) spec fn wf(&self) -> bool {
        &&& self.spec.well_formed()
        &&& self.cells.matches(self.inputs(), self.auth_ids(), self.ids@, self.store.id())
        &&& self.authorities@.len() == self.inputs().len()
        &&& forall|i: int|
            #![trigger self.authorities@[i].constant()]
            #![trigger self.inputs()[i]]
            0 <= i < self.inputs().len() ==> {
                &&& self.auth_ids().contains_key(self.inputs()[i].0)
                &&& self.authorities@[i].constant() == (
                    self.inputs()[i].0,
                    self.auth_ids()[self.inputs()[i].0],
                )
            }
        &&& forall|i: int|
            0 <= i < self.cells.prior_cells.len()
                ==> #[trigger] self.cells.prior_cells[i].accepts_input(
                self.cells.prior_take_caps@[i],
                self.cells.initial_permits@,
                self.store.id(),
            )
    }

    pub(crate) fn new(
        store: Arc<StoreHandle<S, ReadWrite>>,
        task_id: TaskId,
        spec: TaskSpec,
        cells: TaskCells,
        authorities: Tracked<&Authorities>,
        auth_ids: Ghost<IMap<ObjId, AuthorityId>>,
        ids: Ghost<IMap<ObjKey, InstanceId>>,
    ) -> (prepared: Self)
        requires
            cells.matches(spec.view(), auth_ids@, ids@, store.id()),
            forall|obj: ObjId| #[trigger]
                objs_of(spec.view()).contains(obj) ==> authorities@.handles.contains_key(obj)
                    && auth_ids@.contains_key(obj) && authorities@.handles[obj].constant() == (
                    obj,
                    auth_ids@[obj],
                ),
            forall|i: int|
                0 <= i < cells.prior_cells.len() ==> #[trigger] cells.prior_cells[i].accepts_input(
                    cells.prior_take_caps@[i],
                    cells.initial_permits@,
                    store.id(),
                ),
        ensures
            prepared.wf(),
            prepared.task_id() == task_id,
            prepared.inputs() == spec.view(),
            prepared.store_view() == *store,
            prepared.auth_ids() == auth_ids@,
            prepared.outputs() == cell_ids(cells.next_cells@),
    {
        proof {
            use_type_invariant(&spec);
        }
        let Tracked(authorities) = authorities;
        let tracked handles = collect_authority_handles(spec.view(), &authorities.handles);
        proof {
            assert forall|i: int|
                #![trigger handles[i].constant()]
                #![trigger spec.view()[i]]
                0 <= i < spec.view().len() implies auth_ids@.contains_key(spec.view()[i].0)
                && handles[i].constant() == (spec.view()[i].0, auth_ids@[spec.view()[i].0]) by {
                assert(objs_of(spec.view()).contains(spec.view()[i].0));
            }
        }
        PreparedTask { store, task_id, spec, cells, authorities: Tracked(handles), auth_ids, ids }
    }
}

impl<S: CommitStore + 'static> PreparedTask<S> {
    pub fn spawn<T: Task<S::Value> + Send + 'static>(self, pool: &TrustedPool, task: T) -> (handle:
        TaskHandle<S, T>) where T::Output: Send + 'static
        requires
            self.wf(),
        ensures
            handle.wf(),
            handle.task_id() == self.task_id(),
            handle.task() == task,
            handle.outputs() == self.outputs(),
            handle.store() == self.store_view(),
            handle.auth_ids() == self.auth_ids(),
            handle.versions() == declared_versions(self.inputs()),
    {
        match spawn_prepared_impl(pool, self, task, false) {
            Spawned::Joinable(h) => h,
            Spawned::Detached(_) => vstd::pervasive::unreached(),
        }
    }

    pub fn spawn_detached<T: Task<S::Value> + Send + 'static>(
        self,
        pool: &TrustedPool,
        task: T,
    ) -> (submitted: Submitted<(T::Output, Tracked<TaskCompletion>)>) where
        T::Output: Send + 'static,

        requires
            self.wf(),
        ensures
            forall|out: (T::Output, Tracked<TaskCompletion>)| #[trigger]
                submitted.predicate(out) ==> out.1@.task_id() == self.task_id(),
    {
        match spawn_prepared_impl(pool, self, task, true) {
            Spawned::Detached(s) => s,
            Spawned::Joinable(_) => vstd::pervasive::unreached(),
        }
    }
}

} // verus!
