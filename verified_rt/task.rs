#![warn(unsafe_code)]
//! Verified task lifecycle with async dependency waits on worker-local executors.
use std::sync::Arc;
use std::vec::Vec;

use super::authority_cell::{AuthorityCell, PriorCell, PriorToken};
use super::authority_protocol::AuthorityProtocol;
use super::pool::{LocalFuture, PoolHandle, TrustedPool};
use super::state::{Authorities, TerminalPermits};
use super::vdc::{
    lemma_next_slot_seq_entry, lemma_next_slot_seq_len, lemma_prior_slot_seq_entry_obj,
    next_slot_seq, obj_versions_access_set, obj_versions_match_registered_view, prior_slot_seq,
    registered_view_after_verified_rt_registration, task_spec_well_formed, TaskSpec, VTaskId, Vdc,
    VdcState, VerifiedRtExecHandleBundle,
};
use crate::framework::commit::{commit_effects, CommittedEffects};
use crate::framework::permissions::{ObjInvariant, Permit, PermitList};
use crate::framework::spec::sequential::{log_task_ids, Transaction};
use crate::framework::spec::task::{reads_determine_output, TaskExecution, TaskSemantics};
use crate::framework::store::{
    authority_store, reject_access, write_data_objs, writes_within_access, CommitStore, ReadWrite,
    StoreHandle, TaskStore,
};
use crate::framework::types::*;
use vstd::imap::IMap;
use vstd::prelude::*;
use vstd::seq::{group_seq_lemmas, Seq};

// Private fields prevent workers from fabricating completion without an application witness.
mod completion {
    use super::*;

    verus! {

/// Application evidence returned after the worker publishes successor permits.
/// It records the body's execution on the values its permits owned.
#[verifier::reject_recursive_types(V)]
#[verifier::reject_recursive_types(R)]
pub tracked struct TaskCompletion<V, R> {
    ghost task_id: TaskId,
    ghost execution: TaskExecution<V, R>,
}

impl<V, R> TaskCompletion<V, R> {
    pub closed spec fn task_id(self) -> TaskId {
        self.task_id
    }

    pub closed spec fn execution(self) -> TaskExecution<V, R> {
        self.execution
    }
}

pub(super) fn publish_successor_cells<V, R>(
    cells: &Vec<Arc<AuthorityCell>>,
    Tracked(publish_caps_in): Tracked<Seq<AuthorityProtocol::publish_cap>>,
    Tracked(phases_in): Tracked<Seq<AuthorityProtocol::phase>>,
    committed: CommittedEffects<V>,
    Ghost(store_id): Ghost<int>,
    Ghost(task_id): Ghost<TaskId>,
    Ghost(writes): Ghost<Seq<(ObjId, V)>>,
    Ghost(execution): Ghost<TaskExecution<V, R>>,
) -> (done: Tracked<TaskCompletion<V, R>>)
    requires
        committed.matches(store_id, task_id, writes),
        cells.len() == publish_caps_in.len(),
        cells.len() == phases_in.len(),
        cells.len() == committed.permits().view().len(),
        forall|i: int|
            #![trigger publish_caps_in[i].instance_id()]
            0 <= i < cells.len() ==> publish_caps_in[i].instance_id() == cells@[i].inst_id(),
        forall|i: int|
            #![trigger phases_in[i].instance_id()]
            #![trigger phases_in[i].value()]
            0 <= i < cells.len() ==> phases_in[i].instance_id() == cells@[i].inst_id()
                && phases_in[i].value() is Pending,
        forall|i: int|
            #![auto]
            0 <= i < cells.len() ==> committed.permits().view()[i].obj == cells@[i].slot().0
                && committed.permits().view()[i].version() == cells@[i].slot().1
                && committed.permits().view()[i].auth_id == cells@[i].auth_id(),
    ensures
        done@.task_id() == task_id,
        done@.execution() == execution,
{
    let (advanced, Tracked(witness)) = committed.release(
        Ghost(store_id),
        Ghost(task_id),
        Ghost(writes),
    );
    let tracked mut publish_caps = publish_caps_in;
    let tracked mut phases = phases_in;
    let PermitList { len: _, permits: Tracked(mut permit_seq) } = advanced;
    let cell_len = cells.len();
    broadcast use group_seq_lemmas;
    // Publish in reverse order so removing tokens preserves the remaining indices.

    let mut remaining = cell_len;
    while remaining > 0
        invariant
            remaining <= cell_len,
            cell_len == cells.len(),
            publish_caps.len() == remaining,
            phases.len() == remaining,
            permit_seq.len() == remaining,
            forall|j: int|
                #![auto]
                0 <= j < publish_caps.len() ==> publish_caps[j].instance_id()
                    == cells@[j].inst_id(),
            forall|j: int|
                #![trigger phases[j].instance_id()]
                0 <= j < phases.len() ==> phases[j].instance_id() == cells@[j].inst_id(),
            forall|j: int|
                #![trigger phases[j].value()]
                0 <= j < phases.len() ==> phases[j].value() is Pending,
            forall|j: int|
                #![auto]
                0 <= j < permit_seq.len() ==> permit_seq[j].wf() && permit_seq[j].obj
                    == cells@[j].slot().0 && permit_seq[j].version() == cells@[j].slot().1
                    && permit_seq[j].auth_id == cells@[j].auth_id(),
        decreases remaining,
    {
        let tracked cap = publish_caps.tracked_pop();
        let tracked phase = phases.tracked_pop();
        let tracked permit = permit_seq.tracked_pop();
        cells[remaining - 1].publish_permit(Tracked(cap), Tracked(phase), Tracked(permit));
        remaining -= 1;
    }
    Tracked(TaskCompletion { task_id: witness.task_id(), execution })
}

} // verus!
}

use completion::publish_successor_cells;
pub use completion::TaskCompletion;

verus! {

/// The body returns its specified output for the values it reads.
/// Its declared accesses cover every dependency of that output.
pub open spec fn implements<
    S: CommitStore,
    T,
    F: FnOnce(&TaskStore<S>) -> (T, Vec<(ObjId, S::Value)>),
>(body: F, semantics: TaskSemantics<S::Value, T>, reads: ISet<ObjId>) -> bool {
    &&& forall|view: &TaskStore<S>| body.requires((view,))
    &&& forall|view: &TaskStore<S>, out: (T, Vec<(ObjId, S::Value)>)| #[trigger]
        body.ensures((view,), out) ==> (out.0, out.1@) == semantics(view.inputs())
    &&& forall|inputs: IMap<ObjId, S::Value>| #[trigger]
        reads_determine_output(semantics, inputs, reads)
}

/// The task completed by running its body on the values its permits owned.
pub open spec fn finished<V, T>(
    out: (T, Tracked<TaskCompletion<V, T>>),
    task_id: TaskId,
    semantics: TaskSemantics<V, T>,
    reads: ISet<ObjId>,
) -> bool {
    let execution = out.1@.execution();
    &&& out.1@.task_id() == task_id
    &&& execution.reads == reads
    &&& execution.output == semantics(execution.inputs)
    &&& execution.output.0 == out.0
    &&& reads_determine_output(semantics, execution.inputs, reads)
}

#[verifier::reject_recursive_types(V)]
#[verifier::reject_recursive_types(T)]
pub struct TaskHandle<V, T> {
    handle: PoolHandle<(T, Tracked<TaskCompletion<V, T>>)>,
    task_id: Ghost<TaskId>,
    semantics: Ghost<TaskSemantics<V, T>>,
    reads: Ghost<ISet<ObjId>>,
}

impl<V, T> TaskHandle<V, T> {
    pub closed spec fn task_id(&self) -> TaskId {
        self.task_id@
    }

    pub closed spec fn semantics(&self) -> TaskSemantics<V, T> {
        self.semantics@
    }

    pub closed spec fn reads(&self) -> ISet<ObjId> {
        self.reads@
    }

    pub closed spec fn wf(&self) -> bool {
        forall|out: (T, Tracked<TaskCompletion<V, T>>)| #[trigger]
            self.handle.predicate(out) ==> finished(
                out,
                self.task_id(),
                self.semantics(),
                self.reads(),
            )
    }

    pub fn join_with_completion(self) -> (result: Result<
        (T, Tracked<TaskCompletion<V, T>>),
        String,
    >)
        requires
            self.wf(),
        ensures
            match result {
                Ok(out) => finished(out, self.task_id(), self.semantics(), self.reads()),
                Err(_) => true,
            },
    {
        self.handle.join()
    }

    /// Retain successful completion in the controller's existing proof state.
    pub fn join_with_state(self, Tracked(state): Tracked<&mut VdcState>) -> (result: Result<
        T,
        String,
    >)
        requires
            self.wf(),
            old(state).wf(),
            log_task_ids(old(state).log()).contains(self.task_id()),
        ensures
            state.wf(),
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
) -> (result: TaskHandle<S::Value, T>)
    requires
        old(vdc).cells_match(*old(vdc_state)),
        implements(body, semantics, obj_versions_access_set(task_spec.view())),
        authorities.store_id == store.id(),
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
        result.semantics() == semantics,
        result.reads() == obj_versions_access_set(task_spec.view()),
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
{
    spawn_task_impl(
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
    ).unwrap()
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
)
    requires
        old(vdc).cells_match(*old(vdc_state)),
        implements(body, semantics, obj_versions_access_set(task_spec.view())),
        authorities.store_id == store.id(),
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
{
    let _ = spawn_task_impl(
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
    );
}

/// Collect one object's final permit after the controller closes.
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
    let Tracked(permit) = super::pool::block_on(cell.wait_and_take(take_cap));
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

/// One task's dependency cells and authority handles, aligned in task order.
struct TaskRegistration {
    exec_bundle: VerifiedRtExecHandleBundle,
    authority_handles: Tracked<Seq<Arc<ObjInvariant>>>,
}

impl TaskRegistration {
    /// Registration binds every cell and capability to this task's objects and authorities.
    spec fn wf(self, obj_versions: Seq<(ObjId, SeqNum)>) -> bool {
        &&& task_spec_well_formed(obj_versions)
        &&& self.authority_handles@.len() == obj_versions.len()
        &&& self.exec_bundle.prior_cells.len() == obj_versions.len()
        &&& self.exec_bundle.next_cells.len() == obj_versions.len()
        &&& forall|i: int|
            #![trigger self.authority_handles@[i].constant()]
            #![trigger self.exec_bundle.prior_cells[i].slot()]
            #![trigger self.exec_bundle.next_cells[i].slot()]
            0 <= i < obj_versions.len() ==> {
                &&& self.authority_handles@[i].constant().0 == obj_versions[i].0
                &&& self.exec_bundle.prior_cells[i].slot() == prior_slot_seq(obj_versions)[i]
                &&& self.exec_bundle.prior_cells[i].auth_id()
                    == self.authority_handles@[i].constant().1
                &&& self.exec_bundle.next_cells[i].slot() == next_slot_seq(obj_versions)[i]
                &&& self.exec_bundle.next_cells[i].auth_id()
                    == self.authority_handles@[i].constant().1
            }
        &&& self.exec_bundle.prior_take_caps@.len() == self.exec_bundle.prior_cells.len()
        &&& forall|i: int|
            #![auto]
            0 <= i < self.exec_bundle.prior_cells.len()
                ==> self.exec_bundle.prior_cells[i].accepts_input(
                self.exec_bundle.prior_take_caps@[i],
                self.exec_bundle.initial_permits@,
            )
        &&& self.exec_bundle.next_publish_caps@.len() == self.exec_bundle.next_cells.len()
        &&& forall|i: int|
            #![trigger self.exec_bundle.next_publish_caps@[i].instance_id()]
            0 <= i < self.exec_bundle.next_cells.len()
                ==> self.exec_bundle.next_publish_caps@[i].instance_id()
                == self.exec_bundle.next_cells[i].inst_id()
        &&& self.exec_bundle.next_phases@.len() == self.exec_bundle.next_cells.len()
        &&& forall|i: int|
            #![trigger self.exec_bundle.next_phases@[i].instance_id()]
            #![trigger self.exec_bundle.next_phases@[i].value()]
            0 <= i < self.exec_bundle.next_cells.len()
                ==> self.exec_bundle.next_phases@[i].instance_id()
                == self.exec_bundle.next_cells[i].inst_id()
                && self.exec_bundle.next_phases@[i].value() is Pending
    }
}

pub open spec fn authority_ids(authority_handles: IMap<ObjId, Arc<ObjInvariant>>) -> IMap<
    ObjId,
    AuthorityId,
> {
    IMap::new(
        |obj: ObjId| authority_handles.contains_key(obj),
        |obj: ObjId| authority_handles[obj].constant().1,
    )
}

/// Each accessed object uses the authority recorded when the controller was initialized.
/// Registration requires this agreement before using the controller's stored cells.
pub open spec fn genesis_auth_ids_agree(
    st: VdcState,
    authority_handles: IMap<ObjId, Arc<ObjInvariant>>,
    obj_versions: Seq<(ObjId, SeqNum)>,
) -> bool {
    forall|obj: ObjId|
        #![auto]
        obj_versions_access_set(obj_versions).contains(obj) ==> st.auth_ids().contains_key(obj)
            && authority_handles.contains_key(obj) && st.auth_ids()[obj]
            == authority_handles[obj].constant().1
}

pub open spec fn task_authority_handles(
    authority_handles: IMap<ObjId, Arc<ObjInvariant>>,
    obj_versions: Seq<(ObjId, SeqNum)>,
) -> Seq<Arc<ObjInvariant>>
    recommends
        forall|obj: ObjId|
            obj_versions_access_set(obj_versions).contains(obj) ==> authority_handles.contains_key(
                obj,
            ),
{
    Seq::new(obj_versions.len(), |i: int| authority_handles[obj_versions[i].0])
}

/// Each successor cell matches its dependency slot and object authority.
pub(crate) open spec fn cells_align_with_slots_and_auth(
    cells: Seq<Arc<AuthorityCell>>,
    slots: Seq<(ObjId, SeqNum)>,
    auth_ids: IMap<ObjId, AuthorityId>,
) -> bool {
    &&& cells.len() == slots.len()
    &&& forall|i: int|
        #![trigger cells[i].slot()]
        0 <= i < cells.len() ==> cells[i].slot() == slots[i] && auth_ids.contains_key(slots[i].0)
            && cells[i].auth_id() == auth_ids[slots[i].0]
}

/// Each initial or predecessor cell matches its dependency slot and object authority.
pub(crate) open spec fn prior_cells_align_with_slots_and_auth(
    cells: Seq<PriorCell>,
    slots: Seq<(ObjId, SeqNum)>,
    auth_ids: IMap<ObjId, AuthorityId>,
) -> bool {
    &&& cells.len() == slots.len()
    &&& forall|i: int|
        #![trigger cells[i].slot()]
        0 <= i < cells.len() ==> cells[i].slot() == slots[i] && auth_ids.contains_key(slots[i].0)
            && cells[i].auth_id() == auth_ids[slots[i].0]
}

/// Verified projection: clone task-local `Arc` handles into positional order.
proof fn collect_authority_handles(
    obj_versions: Seq<(ObjId, SeqNum)>,
    tracked authority_handles: &IMap<ObjId, Arc<ObjInvariant>>,
) -> (tracked result: Seq<Arc<ObjInvariant>>)
    requires
        forall|obj: ObjId|
            obj_versions_access_set(obj_versions).contains(obj) ==> authority_handles.contains_key(
                obj,
            ),
    ensures
        result == task_authority_handles(*authority_handles, obj_versions),
    decreases obj_versions.len(),
{
    if obj_versions.len() == 0 {
        Seq::<Arc<ObjInvariant>>::tracked_empty()
    } else {
        let prefix = obj_versions.take(obj_versions.len() - 1);
        let tracked mut result = collect_authority_handles(prefix, authority_handles);
        let tracked last = authority_handles.tracked_borrow(
            obj_versions[obj_versions.len() - 1].0,
        ).clone();
        result.tracked_push(last);
        assert(obj_versions == prefix.push(obj_versions[obj_versions.len() - 1]));
        assert(task_authority_handles(*authority_handles, obj_versions) == task_authority_handles(
            *authority_handles,
            prefix,
        ).push(authority_handles[obj_versions[obj_versions.len() - 1].0]));
        result
    }
}

/// Share registration and worker construction; only result delivery differs.
fn spawn_task_impl<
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
    detached: bool,
) -> (result: Option<TaskHandle<S::Value, T>>)
    requires
        old(vdc).cells_match(*old(vdc_state)),
        implements(body, semantics, obj_versions_access_set(task_spec.view())),
        authorities.store_id == store.id(),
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
        match result {
            Some(handle) => !detached && handle.wf() && handle.task_id() == task.id()
                && handle.semantics() == semantics && handle.reads() == obj_versions_access_set(
                task_spec.view(),
            ),
            None => detached,
        },
{
    let task_id = task.get_id();
    let ghost auth_ids = authority_ids(authorities.handles);
    proof {
        use_type_invariant(&task_spec);
    }
    let exec_bundle = vdc.register_task_bundle_with_state(
        task,
        &task_spec,
        Ghost(auth_ids),
        Tracked(vdc_state),
    );
    let tracked authority_handles = collect_authority_handles(
        task_spec.view(),
        &authorities.handles,
    );
    let registration = TaskRegistration {
        exec_bundle,
        authority_handles: Tracked(authority_handles),
    };
    proof {
        lemma_next_slot_seq_len(task_spec.view());
        assert forall|i: int| #![auto] 0 <= i < task_spec.view().len() implies {
            &&& registration.authority_handles@[i].constant().0 == task_spec.view()[i].0
            &&& registration.exec_bundle.prior_cells[i].slot() == prior_slot_seq(
                task_spec.view(),
            )[i]
            &&& registration.exec_bundle.prior_cells[i].auth_id()
                == registration.authority_handles@[i].constant().1
            &&& registration.exec_bundle.next_cells[i].slot() == next_slot_seq(task_spec.view())[i]
            &&& registration.exec_bundle.next_cells[i].auth_id()
                == registration.authority_handles@[i].constant().1
        } by {
            lemma_prior_slot_seq_entry_obj(task_spec.view(), i);
            lemma_next_slot_seq_entry(task_spec.view(), i);
        }
    }
    let ghost reads = obj_versions_access_set(task_spec.view());
    let obj_versions = task_spec.into_vec();
    proof {
        assert forall|i: int|
            0 <= i < registration.authority_handles@.len() implies authority_store(
            #[trigger] registration.authority_handles@[i].constant().1,
        ) == store.id() by {
            assert(authorities.handles.contains_key(obj_versions@[i].0));
        }
    }
    let worker = move || -> (future: LocalFuture<(T, Tracked<TaskCompletion<S::Value, T>>)>)
        ensures
            forall|out: (T, Tracked<TaskCompletion<S::Value, T>>)| #[trigger]
                future.predicate(out) ==> finished(out, task_id, semantics, reads),
        {
            LocalFuture::new(
                run_registered_task(
                    store,
                    task_id,
                    obj_versions,
                    registration,
                    Ghost(semantics),
                    body,
                ),
            )
        };
    if detached {
        pool.submit_detached(worker);
        None
    } else {
        let handle = pool.submit(worker);
        Some(
            TaskHandle {
                handle,
                task_id: Ghost(task_id),
                semantics: Ghost(semantics),
                reads: Ghost(reads),
            },
        )
    }
}

async fn run_registered_task<
    S: CommitStore + 'static,
    F: FnOnce(&TaskStore<S>) -> (T, Vec<(ObjId, S::Value)>) + Send + 'static,
    T: Send + 'static,
>(
    store: Arc<StoreHandle<S, ReadWrite>>,
    task_id: TaskId,
    obj_versions: Vec<(ObjId, SeqNum)>,
    registration: TaskRegistration,
    semantics: Ghost<TaskSemantics<S::Value, T>>,
    body: F,
) -> (result: (T, Tracked<TaskCompletion<S::Value, T>>))
    requires
        implements(body, semantics@, obj_versions_access_set(obj_versions@)),
        registration.wf(obj_versions@),
        forall|i: int|
            0 <= i < registration.authority_handles@.len() ==> authority_store(
                #[trigger] registration.authority_handles@[i].constant().1,
            ) == store.id(),
    ensures
        finished(result, task_id, semantics@, obj_versions_access_set(obj_versions@)),
{
    let TaskRegistration { exec_bundle, authority_handles: Tracked(authority_handles) } =
        registration;
    let VerifiedRtExecHandleBundle {
        prior_cells,
        next_cells,
        prior_take_caps: Tracked(mut take_caps),
        initial_permits: Tracked(mut initial_permits),
        next_publish_caps: Tracked(publish_caps),
        next_phases: Tracked(phases),
    } = exec_bundle;

    // Acquire permits in reverse order, then prepend each to preserve task order.
    let tracked mut prior_permits = Seq::<Permit>::tracked_empty();
    broadcast use group_seq_lemmas;

    let mut remaining = prior_cells.len();
    while remaining > 0
        invariant
            remaining <= prior_cells.len(),
            take_caps.len() == remaining,
            task_spec_well_formed(obj_versions@),
            prior_cells.len() == obj_versions.len(),
            prior_permits.len() == prior_cells.len() - remaining,
            forall|k: int|
                #![auto]
                0 <= k < take_caps.len() ==> prior_cells@[k].accepts_input(
                    take_caps[k],
                    initial_permits,
                ),
            // Dependency slots stay fixed while their permits are acquired.
            forall|k: int|
                #![trigger prior_cells@[k].slot()]
                0 <= k < prior_cells.len() ==> prior_cells@[k].slot() == obj_versions@[k],
            // Collected permits cover the suffix in task order.
            forall|k: int|
                #![auto]
                0 <= k < prior_permits.len() ==> prior_permits[k].wf() && prior_permits[k].obj
                    == obj_versions@[remaining as int + k].0 && prior_permits[k].version()
                    == obj_versions@[remaining as int + k].1 && prior_permits[k].auth_id
                    == prior_cells@[remaining as int + k].auth_id(),
        decreases remaining,
    {
        let tracked token;
        proof {
            let ghost previous_initial = initial_permits;
            let ghost previous_caps = take_caps;
            let tracked cap = take_caps.tracked_pop();
            token =
            match &prior_cells@[remaining - 1] {
                PriorCell::Initial(ids) => PriorToken::Initial(
                    initial_permits.tracked_remove(ids@.0),
                ),
                PriorCell::Predecessor(_) => PriorToken::Predecessor(cap.tracked_unwrap()),
            };
            assert forall|k: int|
                #![auto]
                0 <= k < remaining - 1 implies prior_cells@[k].accepts_input(
                take_caps[k],
                initial_permits,
            ) by {
                assert(prior_cells@[k].accepts_input(previous_caps[k], previous_initial));
                lemma_prior_slot_seq_entry_obj(obj_versions@, k);
                lemma_prior_slot_seq_entry_obj(obj_versions@, remaining - 1);
                assert(prior_cells@[k].slot().0 != prior_cells@[remaining - 1].slot().0);
            }
        }
        let Tracked(permit) = prior_cells[remaining - 1].wait_and_take(Tracked(token)).await ;
        proof {
            prior_permits.tracked_insert(0, permit);
        }
        remaining -= 1;
    }

    // Hold all permits while the body reads and returns its writes.
    let permits = PermitList { len: obj_versions.len(), permits: Tracked(prior_permits) };
    proof {
        assert forall|i: int|
            #![trigger permits.view()[i]]
            #![trigger obj_versions@[i].0]
            0 <= i < obj_versions.len() implies permits.view()[i].obj == obj_versions@[i].0
            && authority_store(permits.view()[i].object.auth_id()) == store.id() by {
            assert(authority_handles[i].constant().1 == prior_cells@[i].auth_id());
        }
        assert(permits.objs() =~= write_data_objs(obj_versions@)) by {
            assert forall|obj: ObjId| #[trigger]
                permits.objs().contains(obj) implies write_data_objs(obj_versions@).contains(
                obj,
            ) by {
                let i = choose|i: int|
                    0 <= i < permits.view().len() && #[trigger] permits.view()[i].obj == obj;
                assert(obj_versions@[i].0 == obj);
            }
        }
    }
    let view = TaskStore::new(&*store, &obj_versions, permits);
    let (value, write_data) = body(&view);
    let ghost execution = TaskExecution {
        inputs: view.inputs(),
        reads: obj_versions_access_set(obj_versions@),
        output: (value, write_data@),
    };
    let permits = view.into_permits();
    if !writes_within_access(&write_data, &obj_versions) {
        reject_access();
    }
    let committed = commit_effects(
        &*store,
        task_id,
        &write_data,
        Tracked(&authority_handles),
        permits,
    );

    let ghost advanced = committed.permits();
    proof {
        lemma_next_slot_seq_len(obj_versions@);
        assert forall|i: int| #![auto] 0 <= i < next_cells.len() implies {
            &&& advanced.view()[i].obj == next_cells@[i].slot().0
            &&& advanced.view()[i].version() == next_cells@[i].slot().1
            &&& advanced.view()[i].auth_id == next_cells@[i].auth_id()
        } by {
            lemma_next_slot_seq_entry(obj_versions@, i);
        }
    }
    let completion = publish_successor_cells(
        &next_cells,
        Tracked(publish_caps),
        Tracked(phases),
        committed,
        Ghost(store.id()),
        Ghost(task_id),
        Ghost(write_data@),
        Ghost(execution),
    );
    (value, completion)
}

} // verus!
