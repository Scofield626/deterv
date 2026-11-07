//! One handle for a pessimistic run: the pool, the store, the controller, its proof state, and a
//! handle for each spawned task.
//!
//! `finish` and the other `DeterministicRuntime` items are in `liveness.rs`, so the fields and the
//! views they read are `pub(super)`.
use std::sync::Arc;
use std::vec::Vec;

use super::pool::{Submitted, TrustedPool};
use super::refinement::handle_tasks;
use super::spec::{agrees, Authorities};
use super::task::{spawn_requires, spawn_task_impl, Spawned, TaskCompletion, TaskHandle};
use super::vdc::{registered_task, TaskSpec, VTaskId, Vdc, VdcState, VdcView};
use crate::framework::spec::runtime::DeterministicRuntime;
use crate::framework::spec::sequential::Transaction;
use crate::framework::spec::task::Task;
use crate::framework::store::{CommitStore, ReadWrite, StoreHandle};
use crate::framework::types::*;
use vstd::imap::IMap;
use vstd::prelude::*;

verus! {

/// One execution run of tasks of type `T`.
#[verifier::reject_recursive_types(S)]
#[verifier::reject_recursive_types(T)]
pub struct Runtime<S: CommitStore, T: Task<S::Value>> {
    pub(super) pool: TrustedPool,
    pub(super) store: Arc<StoreHandle<S, ReadWrite>>,
    pub(super) vdc: Vdc,
    pub(super) state: Tracked<VdcState>,
    pub(super) authorities: Tracked<Authorities>,
    /// One handle per logged task, in log order; each holds its task.
    pub(super) handles: Vec<TaskHandle<S, T>>,
}

impl<S: CommitStore, T: Task<S::Value>> Runtime<S, T> {
    /// Registration history, completions, and publication receipts.
    pub open(super) spec fn state(&self) -> VdcState {
        self.state@
    }

    /// The store that tasks read and write.
    pub open(super) spec fn store_view(&self) -> StoreHandle<S, ReadWrite> {
        *self.store
    }

    /// The spawned tasks, in log order.
    pub open(super) spec fn spawned_tasks(&self) -> Seq<T> {
        handle_tasks(self.handles@)
    }

    /// Registration is open, the history is well formed, and the controller and authorities agree.
    pub open spec fn is_open(&self) -> bool {
        &&& self.state().wf()
        &&& !self.state().is_closed()
        &&& self.agrees()
    }

    pub open(super) spec fn agrees(&self) -> bool {
        agrees(self.vdc, self.state@, self.authorities@)
    }

    /// Handle `i` joins log entry `i`, whose worker reads this store under this run's authorities.
    pub open(super) spec fn handles_match_log(&self) -> bool {
        let log = self.state().log();
        &&& self.handles.len() == log.len()
        &&& forall|i: int|
            0 <= i < log.len() ==> {
                let h = #[trigger] self.handles@[i];
                &&& h.wf()
                &&& h.task_id() == log[i].task_id
                &&& self.state().registered_outputs(h.task_id(), h.outputs())
                &&& h.store() == self.store_view()
                &&& h.auth_ids() == self.state().auth_ids()
            }
    }

    /// Start a run whose objects begin at the initial version, each with a fresh authority.
    pub fn new(pool: TrustedPool, store: Arc<StoreHandle<S, ReadWrite>>, objects: &Vec<ObjId>) -> (rt:
        Self)
        requires
            forall|i: int, j: int|
                0 <= i < j < objects.len() ==> (#[trigger] objects@[i]) != (#[trigger] objects@[j]),
        ensures
            rt.wf(),
            rt.tasks() == Seq::<T>::empty(),
            rt.store_view() == *store,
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
        let rt = Runtime {
            pool,
            store,
            vdc,
            state: Tracked(state),
            authorities: Tracked(authorities),
            handles: Vec::new(),
        };
        assert(rt.tasks() =~= Seq::<T>::empty());
        rt
    }

    /// Allocate a task ID without wraparound. Exhaustion leaves the history unchanged.
    pub fn next_task_id(&mut self) -> (task: Option<VTaskId>)
        requires
            old(self).is_open(),
        ensures
            self.is_open(),
            old(self).wf() ==> self.wf(),
            self.tasks() == old(self).tasks(),
            self.store_view() == old(self).store_view(),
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

impl<S: CommitStore + 'static, T: Task<S::Value> + Send + 'static> Runtime<S, T> where
    T::Output: Send + 'static,
 {
    /// Register a task and enqueue its async lifecycle on a worker-local executor.
    pub fn spawn(&mut self, task_spec: TaskSpec, id: VTaskId, task: T)
        requires
            old(self).wf(),
            spawn_requires(old(self).state(), id.id(), task_spec.view()),
        ensures
            self.wf(),
            self.tasks() == old(self).tasks().push(task),
            self.init_state() == old(self).init_state(),
            self.store_view() == old(self).store_view(),
            registered_task(old(self).state(), self.state(), id.id(), task_spec.view()),
    {
        let ghost spawned = task;
        let handle = match spawn_task_impl(
            &self.pool,
            self.store.clone(),
            &mut self.vdc,
            task_spec,
            id,
            Tracked(self.state.borrow_mut()),
            Tracked(self.authorities.borrow()),
            task,
            false,
        ) {
            Spawned::Joinable(handle) => handle,
            Spawned::Detached(_) => vstd::pervasive::unreached(),
        };
        let ghost handles = self.handles@;
        self.handles.push(handle);
        assert(handle_tasks(self.handles@) =~= handle_tasks(handles).push(spawned));
    }

    /// Detached variant of [`Runtime::spawn`]; afterwards `finish` is unavailable.
    ///
    /// Uses the same registration and worker lifecycle without allocating a result channel.
    /// Callers provide any completion accounting they need.
    /// Pool shutdown drains these tasks through commit and successor publication.
    pub fn spawn_detached(&mut self, task_spec: TaskSpec, id: VTaskId, task: T) -> (submitted:
        Submitted<(T::Output, Tracked<TaskCompletion>)>)
        requires
            old(self).is_open(),
            spawn_requires(old(self).state(), id.id(), task_spec.view()),
        ensures
            self.is_open(),
            self.store_view() == old(self).store_view(),
            registered_task(old(self).state(), self.state(), id.id(), task_spec.view()),
            // The pool accepted this task's worker.
            forall|out: (T::Output, Tracked<TaskCompletion>)| #[trigger]
                submitted.predicate(out) ==> out.1@.task_id() == id.id(),
    {
        match spawn_task_impl(
            &self.pool,
            self.store.clone(),
            &mut self.vdc,
            task_spec,
            id,
            Tracked(self.state.borrow_mut()),
            Tracked(self.authorities.borrow()),
            task,
            true,
        ) {
            Spawned::Detached(submitted) => submitted,
            Spawned::Joinable(_) => vstd::pervasive::unreached(),
        }
    }
}

} // verus!
