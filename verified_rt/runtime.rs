//! One handle for a pessimistic run: the pool, the store, the controller, and its proof state.
//!
//! Callers see `wf()`, the history `state()`, and the store `store_view()`; the controller and
//! authorities stay inside.
//! `finish` is in `liveness.rs`, so the fields and the `state`, `store_view`, and `agrees` views
//! are `pub(super)`.
use std::sync::Arc;
use std::vec::Vec;

use super::pool::{no_pool_job_panics, Submitted, TrustedPool};
use super::spec::{agrees, Authorities};
use super::task::{spawn_requires, spawn_task_impl, Spawned, TaskCompletion, TaskHandle};
use super::vdc::{
    first_occurrence_map, registered_task, TaskSpec, VTaskId, Vdc, VdcState, VdcView,
};
use crate::framework::spec::sequential::Transaction;
use crate::framework::spec::task::TaskSemantics;
use crate::framework::store::{deterministic_body, CommitStore, ReadWrite, StoreHandle, TaskStore};
use crate::framework::types::*;
use vstd::imap::IMap;
use vstd::prelude::*;

verus! {

/// One execution run.
/// Handles passed to `join` and `finish` must come from this runtime; the contracts do not check
/// the origin of empty-access handles.
#[verifier::reject_recursive_types(S)]
pub struct Runtime<S> {
    pub(super) pool: TrustedPool,
    pub(super) store: Arc<StoreHandle<S, ReadWrite>>,
    pub(super) vdc: Vdc,
    pub(super) state: Tracked<VdcState>,
    pub(super) authorities: Tracked<Authorities>,
}

impl<S: CommitStore> Runtime<S> {
    /// Registration history, completions, and publication receipts.
    pub open(super) spec fn state(&self) -> VdcState {
        self.state@
    }

    /// The store that tasks read and write.
    pub open(super) spec fn store_view(&self) -> StoreHandle<S, ReadWrite> {
        *self.store
    }

    /// Each declared object's value at its input version, under the object's recorded authority.
    pub open spec fn inputs(&self, obj_versions: Seq<(ObjId, SeqNum)>) -> IMap<ObjId, S::Value> {
        self.store_view().values_at(self.state().auth_ids(), first_occurrence_map(obj_versions))
    }

    /// `self` and `other` share the store and authorities, so each task gets the same inputs.
    pub open spec fn same_inputs(&self, other: &Self) -> bool {
        &&& self.store_view() == other.store_view()
        &&& self.state().auth_ids() == other.state().auth_ids()
    }

    /// The history is well formed, and the controller and setup authorities agree with it.
    pub open spec fn wf(&self) -> bool {
        self.state().wf() && self.agrees()
    }

    pub open(super) spec fn agrees(&self) -> bool {
        agrees(self.vdc, self.state@, self.authorities@)
    }

    /// Start a run whose objects begin at the initial version, each with a fresh authority.
    pub fn new(
        pool: TrustedPool,
        store: Arc<StoreHandle<S, ReadWrite>>,
        objects: &Vec<ObjId>,
    ) -> (rt: Self)
        requires
            forall|i: int, j: int|
                0 <= i < j < objects.len() ==> (#[trigger] objects@[i]) != (#[trigger] objects@[j]),
        ensures
            rt.wf(),
            rt.store_view() == *store,
            !rt.state().is_closed(),
            rt.state().log() == Seq::<Transaction>::empty(),
            rt.state().registered() == IMap::<ObjId, SeqNum>::empty(),
            rt.state().completed() == ISet::<TaskId>::empty(),
            forall|obj: ObjId| #[trigger]
                rt.state().auth_ids().contains_key(obj) <==> objects@.contains(obj),
    {
        let (mut vdc, Tracked(mut state)) = Vdc::with_capacity(objects.len());
        let ghost head = IMap::new(
            |obj: ObjId| objects@.contains(obj),
            |_obj: ObjId| SeqNum { value: INITIAL_VERSION },
        );
        // A finite domain, as authority creation requires.
        assert(head.dom() == objects@.to_set().to_iset());
        let tracked (authorities, permits) = Authorities::new(head);
        // Instantiate the authority postcondition, which triggers on `head[obj]`, at each object.
        assert forall|i: int| 0 <= i < objects.len() implies head.contains_key(
            #[trigger] objects@[i],
        ) && head[objects@[i]].value == INITIAL_VERSION by {
            assert(objects@.contains(objects@[i]));
        }
        vdc.register_initial_permissions(objects, Tracked(permits), Tracked(&mut state));
        Runtime { pool, store, vdc, state: Tracked(state), authorities: Tracked(authorities) }
    }

    /// Allocate a task ID without wraparound. Exhaustion leaves the history unchanged.
    pub fn next_task_id(&mut self) -> (task: Option<VTaskId>)
        requires
            old(self).wf(),
            !old(self).state().is_closed(),
        ensures
            self.wf(),
            self.same_inputs(old(self)),
            self.state()@ == (VdcView {
                allocated_task_ids: self.state()@.allocated_task_ids,
                ..old(self).state()@
            }),
            match task {
                Some(task) => !old(self).state().allocated_task_ids().contains(task.id())
                    && self.state().allocated_task_ids() == old(
                    self,
                ).state().allocated_task_ids().insert(task.id()),
                None => self.state().allocated_task_ids() == old(self).state().allocated_task_ids(),
            },
    {
        self.vdc.next_task_id_with_state(Tracked(self.state.borrow_mut()))
    }

    /// Join a task and record its completion.
    /// Receipts for its inputs show that each producer published first.
    /// The handle must come from this runtime; see `Runtime`.
    pub fn join<T>(&mut self, handle: TaskHandle<T>) -> (result: Result<T, String>)
        requires
            old(self).wf(),
            handle.wf(),
            old(self).state().registered_outputs(handle.task_id(), handle.outputs()),
            old(self).state().inputs_published(handle.task_id()),
        ensures
            self.wf(),
            self.same_inputs(old(self)),
            no_pool_job_panics() ==> result is Ok,
            self.state()@ == (VdcView { completed: self.state()@.completed, ..old(self).state()@ }),
            self.state().completed() == match result {
                Ok(_) => old(self).state().completed().insert(handle.task_id()),
                Err(_) => old(self).state().completed(),
            },
            result is Ok ==> result->Ok_0 == handle.result(),
    {
        handle.join_with_state(Tracked(self.state.borrow_mut()))
    }

    /// The run's store, for reads outside tasks.
    pub fn store(&self) -> (store: &StoreHandle<S, ReadWrite>)
        ensures
            *store == self.store_view(),
    {
        &*self.store
    }

    /// Give up the run's proof state and pass the pool to `stop`, which can shut it down.
    /// The controller is dropped after `stop` returns, so a timer read inside `stop` excludes it.
    pub fn into_pool<R, F: FnOnce(TrustedPool) -> R>(self, stop: F) -> R
        requires
            forall|pool: TrustedPool| stop.requires((pool,)),
    {
        stop(self.pool)
    }
}

impl<S: CommitStore + 'static> Runtime<S> {
    /// Register a task and enqueue its async lifecycle on a worker-local executor.
    pub fn spawn<
        F: FnOnce(&TaskStore<S>) -> (T, Vec<(ObjId, S::Value)>) + Send + 'static,
        T: Send + 'static,
    >(
        &mut self,
        task_spec: TaskSpec,
        task: VTaskId,
        Ghost(semantics): Ghost<TaskSemantics<S::Value, T>>,
        body: F,
    ) -> (handle: TaskHandle<T>)
        requires
            old(self).wf(),
            spawn_requires(old(self).state(), task.id(), task_spec.view()),
            forall|view: &TaskStore<S>| body.requires((view,)),
            deterministic_body(body, semantics),
        ensures
            self.wf(),
            self.same_inputs(old(self)),
            registered_task(old(self).state(), self.state(), task.id(), task_spec.view()),
            handle.wf(),
            handle.task_id() == task.id(),
            handle.result() == semantics(old(self).inputs(task_spec.view())).result,
            self.state().registered_outputs(task.id(), handle.outputs()),
    {
        match spawn_task_impl(
            &self.pool,
            self.store.clone(),
            &mut self.vdc,
            task_spec,
            task,
            Tracked(self.state.borrow_mut()),
            Tracked(self.authorities.borrow()),
            Ghost(semantics),
            body,
            false,
        ) {
            Spawned::Joinable(handle) => handle,
            Spawned::Detached(_) => vstd::pervasive::unreached(),
        }
    }

    /// Detached variant of [`Runtime::spawn`].
    ///
    /// Uses the same registration and worker lifecycle without allocating a result channel.
    /// Callers provide any completion accounting they need.
    /// Pool shutdown drains these tasks through commit and successor publication.
    pub fn spawn_detached<
        F: FnOnce(&TaskStore<S>) -> (T, Vec<(ObjId, S::Value)>) + Send + 'static,
        T: Send + 'static,
    >(
        &mut self,
        task_spec: TaskSpec,
        task: VTaskId,
        Ghost(semantics): Ghost<TaskSemantics<S::Value, T>>,
        body: F,
    ) -> (submitted: Submitted<(T, Tracked<TaskCompletion>)>)
        requires
            old(self).wf(),
            spawn_requires(old(self).state(), task.id(), task_spec.view()),
            forall|view: &TaskStore<S>| body.requires((view,)),
            deterministic_body(body, semantics),
        ensures
            self.wf(),
            self.same_inputs(old(self)),
            registered_task(old(self).state(), self.state(), task.id(), task_spec.view()),
            // The pool accepted this task's worker.
            forall|out: (T, Tracked<TaskCompletion>)| #[trigger]
                submitted.predicate(out) ==> out.1@.task_id() == task.id(),
    {
        match spawn_task_impl(
            &self.pool,
            self.store.clone(),
            &mut self.vdc,
            task_spec,
            task,
            Tracked(self.state.borrow_mut()),
            Tracked(self.authorities.borrow()),
            Ghost(semantics),
            body,
            true,
        ) {
            Spawned::Detached(submitted) => submitted,
            Spawned::Joinable(_) => vstd::pervasive::unreached(),
        }
    }
}

} // verus!
