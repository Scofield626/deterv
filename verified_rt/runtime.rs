//! One handle for a pessimistic run: the pool, the store, the controller, its proof state, and a
//! handle for each spawned task.
//!
//! `finish` joins tasks in log order under a frontier invariant and implements the top-level
//! `DeterministicRuntime` statement for the registration log. Verus proves what a returning
//! `finish` produces; eventual return also assumes fair scheduling and that tasks and storage
//! terminate.
use std::sync::Arc;
use std::vec::Vec;

use super::pool::{propagate_panic, Submitted, TrustedPool};
use super::refinement::lemma_serial_values;
use super::spec::{agrees, state_after, Authorities};
use super::task::{spawn_task_impl, tasks_of, Spawned, TaskCompletion, TaskHandle};
use super::vdc::{
    input_versions, registered_task, spawn_requires, TaskSpec, VTaskId, Vdc, VdcState, VdcView,
};
use crate::framework::spec::runtime::DeterministicRuntime;
use crate::framework::spec::sequential::{log_task_ids, Transaction};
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
        tasks_of(self.handles@)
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
        let tracked (authorities, permits) = Authorities::new(objects@.to_set().to_iset());
        proof {
            state.record_initial_permits(permits);
        }
        Runtime {
            pool,
            store,
            vdc,
            state: Tracked(state),
            authorities: Tracked(authorities),
            handles: Vec::new(),
        }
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
        self.vdc.next_task_id(Tracked(self.state.borrow_mut()))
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
        self.handles.push(handle);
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

/// The earliest log position whose task is not in `done`, or `log.len()` when all are done.
pub open spec fn frontier(log: Seq<Transaction>, done: ISet<TaskId>) -> int
    decreases log.len(),
{
    if log.len() > 0 && done.contains(log[0].task_id) {
        1 + frontier(log.drop_first(), done)
    } else {
        0
    }
}

/// Every task before the frontier is done, and the task at the frontier is not.
pub proof fn lemma_frontier(log: Seq<Transaction>, done: ISet<TaskId>)
    ensures
        0 <= frontier(log, done) <= log.len(),
        forall|q: int| 0 <= q < frontier(log, done) ==> done.contains(#[trigger] log[q].task_id),
        frontier(log, done) < log.len() ==> !done.contains(log[frontier(log, done)].task_id),
    decreases log.len(),
{
    if log.len() > 0 && done.contains(log[0].task_id) {
        lemma_frontier(log.drop_first(), done);
        assert(forall|q: int| 0 < q < log.len() ==> #[trigger] log[q] == log.drop_first()[q - 1]);
    }
}

/// A growing done set never moves the frontier back; completing the frontier task moves it forward.
pub proof fn lemma_frontier_monotone(log: Seq<Transaction>, done: ISet<TaskId>, later: ISet<TaskId>)
    requires
        done.subset_of(later),
    ensures
        frontier(log, done) <= frontier(log, later),
        frontier(log, done) < log.len() && later.contains(log[frontier(log, done)].task_id)
            ==> frontier(log, later) > frontier(log, done),
{
    lemma_frontier(log, done);
    lemma_frontier(log, later);
}

impl<S: CommitStore, T: Task<S::Value>> DeterministicRuntime<S, T> for Runtime<S, T> {
    open spec fn tasks(&self) -> Seq<T> {
        self.spawned_tasks()
    }

    open spec fn init_state(&self) -> IMap<ObjId, S::Value> {
        state_after(self.store_view(), self.state().auth_ids(), self.state().log(), 0)
    }

    open spec fn final_state(&self) -> IMap<ObjId, S::Value> {
        state_after(
            self.store_view(),
            self.state().auth_ids(),
            self.state().log(),
            self.state().log().len() as int,
        )
    }

    open spec fn wf(&self) -> bool {
        self.is_open() && self.handles_match_log()
    }

    /// Close registration and join tasks in log order.
    /// Its return also certifies that every logged task completed.
    fn finish(&mut self) -> (results: Vec<T::Output>)
        ensures
            self.state().is_closed(),
            self.state().log() == old(self).state().log(),
            self.state().completed() == log_task_ids(old(self).state().log()),
    {
        let mut handles = Vec::new();
        core::mem::swap(&mut handles, &mut self.handles);
        let ghost store = self.store_view();
        let tracked state = self.state.borrow_mut();
        let ghost log = state.log();
        let ghost auth_ids = state.auth_ids();
        let ghost jobs = handles@;
        proof {
            state.close();
            lemma_frontier(log, state.completed());
        }

        // Frontier induction: each join moves the frontier past the joined task.
        let mut results = Vec::new();
        for handle in join: handles.into_iter()
            invariant
                join.seq() == jobs,
                jobs.len() == log.len(),
                results.len() == join.index(),
                state.wf(),
                state.is_closed(),
                state.log() == log,
                state.auth_ids() == auth_ids,
                forall|i: int|
                    0 <= i < jobs.len() ==> (#[trigger] jobs[i]).wf() && jobs[i].task_id()
                        == log[i].task_id && state.registered_outputs(
                        jobs[i].task_id(),
                        jobs[i].outputs(),
                    ),
                join.index() <= frontier(log, state.completed()),
                // Each joined task returned its result and its worker's proof of committed writes.
                forall|i: int|
                    0 <= i < join.index() ==> results@[i] == (#[trigger] jobs[i]).result()
                        && jobs[i].committed(),
        {
            let ghost before = state.completed();
            proof {
                // Frontier progress, checked part: every earlier task completed, so this task's inputs have receipts.
                lemma_frontier(log, state.completed());
                state.lemma_prefix_published(join.index());
            }
            let value = match handle.join_with_state(Tracked(state)) {
                Ok(value) => value,
                Err(error) => propagate_panic(error),
            };
            results.push(value);
            proof {
                // Recording the joined task keeps the join index at or below the frontier.
                lemma_frontier_monotone(log, before, state.completed());
            }
        }
        proof {
            lemma_frontier(log, state.completed());
            // Joined tasks, in log order, give the sequential results and stored values.
            assert forall|i: int| 0 <= i < jobs.len() implies (#[trigger] jobs[i]).versions()
                == input_versions(log, i) && jobs[i].versions().dom().subset_of(auth_ids.dom()) by {
                jobs[i].lemma_input_versions(*state, i);
            }
            lemma_serial_values(store, auth_ids, log, jobs);
        }
        results
    }
}

} // verus!
