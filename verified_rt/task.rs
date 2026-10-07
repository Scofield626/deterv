#![warn(unsafe_code)]
//! Verified task lifecycle with async dependency waits on worker-local executors.
use std::sync::Arc;
use std::vec::Vec;

use super::authority_cell::{AuthorityCell, PriorCell, PriorToken};
use super::authority_protocol::AuthorityProtocol;
use super::pool::{LocalFuture, PoolHandle, TrustedPool};
use super::state::ConcurrentRtState;
use super::vdc::{
    lemma_next_slot_seq_entry, lemma_next_slot_seq_len, lemma_prior_slot_seq_entry_obj,
    next_slot_seq, obj_versions_access_set, obj_versions_match_registered_view, prior_slot_seq,
    registered_view_after_verified_rt_registration, task_spec_well_formed, TaskSpec, VTaskId, Vdc,
    VdcState, VerifiedRtExecHandleBundle,
};
use crate::framework::commit::commit_effects;
use crate::framework::permissions::{ObjInvariant, Permit, PermitList};
use crate::framework::spec::sequential::{log_task_ids, Transaction};
use crate::framework::store::{
    reject_access, write_data_objs, writes_within_access, CommitStore, ReadWrite, StoreHandle,
    TaskStore,
};
use crate::framework::types::*;
use vstd::imap::IMap;
use vstd::prelude::*;
use vstd::seq::{group_seq_lemmas, Seq};

verus! {

/// Evidence returned only after a worker has applied effects and published successors.
pub tracked struct TaskCompletion {
    ghost task_id: TaskId,
    ghost controller: int,
}

impl TaskCompletion {
    pub closed spec fn task_id(self) -> TaskId {
        self.task_id
    }

    pub closed spec fn controller(self) -> int {
        self.controller
    }
}

#[verifier::reject_recursive_types(T)]
pub struct TaskHandle<T> {
    handle: PoolHandle<(T, Tracked<TaskCompletion>)>,
    task_id: Ghost<TaskId>,
    controller: Ghost<int>,
}

impl<T> TaskHandle<T> {
    pub closed spec fn task_id(&self) -> TaskId {
        self.task_id@
    }

    pub closed spec fn controller(&self) -> int {
        self.controller@
    }

    pub closed spec fn wf(&self) -> bool {
        forall|out: (T, Tracked<TaskCompletion>)| #[trigger]
            self.handle.predicate(out) ==> out.1@.task_id() == self.task_id() && out.1@.controller()
                == self.controller()
    }

    pub fn join_with_completion(self) -> (result: Result<(T, Tracked<TaskCompletion>), String>)
        requires
            self.wf(),
        ensures
            match result {
                Ok(out) => out.1@.task_id() == self.task_id() && out.1@.controller()
                    == self.controller(),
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
            old(state).history_wf(),
            self.controller() == old(state).controller(),
            log_task_ids(old(state).log()).contains(self.task_id()),
        ensures
            state.history_wf(),
            state.controller() == old(state).controller(),
            state.is_closed() == old(state).is_closed(),
            state.harvested() == old(state).harvested(),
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
    vdc: Arc<Vdc>,
    task_spec: TaskSpec,
    task: VTaskId,
    Tracked(vdc_state): Tracked<&mut VdcState>,
    Tracked(conc_state): Tracked<&mut ConcurrentRtState>,
    body: F,
) -> (result: TaskHandle<T>)
    requires
        forall|view: &TaskStore<S>| body.requires((view,)),
        vdc.state_matches(*old(vdc_state)),
        !old(vdc_state).is_closed(),
        task.controller() == vdc.id(),
        old(vdc_state).allocated_task_ids().contains(task.id()),
        !log_task_ids(old(vdc_state).log()).contains(task.id()),
        obj_versions_match_registered_view(old(vdc_state).registered(), task_spec.view()),
        forall|obj: ObjId|
            #![auto]
            obj_versions_access_set(task_spec.view()).contains(obj) && old(
                vdc_state,
            ).registered().contains_key(obj) ==> old(vdc_state).registered()[obj].value
                < MAX_VERSION,
        old(conc_state).wf(),
        forall|obj: ObjId|
            #![auto]
            obj_versions_access_set(task_spec.view()).contains(obj) ==> old(
                conc_state,
            ).invariants@.contains_key(obj),
        genesis_auth_ids_agree(*old(vdc_state), old(conc_state).invariants@, task_spec.view()),
    ensures
        result.wf(),
        result.task_id() == task.id(),
        result.controller() == vdc.id(),
        vdc.state_matches(*vdc_state),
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
        conc_state.wf(),
        conc_state.invariants@ == old(conc_state).invariants@,
        conc_state.terminal_permits@ == old(conc_state).terminal_permits@,
{
    let task_id: TaskId = task.get_id();
    let registration = register_task_concurrent(
        &vdc,
        &task_spec,
        task,
        Tracked(vdc_state),
        Tracked(conc_state),
    );
    let obj_versions = task_spec.into_vec();
    let ghost controller = vdc.id();
    let worker = move || -> (future: LocalFuture<(T, Tracked<TaskCompletion>)>)
        ensures
            forall|out: (T, Tracked<TaskCompletion>)| #[trigger]
                future.predicate(out) ==> out.1@.task_id() == task_id && out.1@.controller()
                    == controller,
        {
            LocalFuture::new(
                run_registered_task_concurrent(
                    store,
                    vdc,
                    task_id,
                    obj_versions,
                    registration,
                    body,
                ),
            )
        };
    let handle = pool.submit(worker);
    TaskHandle { handle, task_id: Ghost(task_id), controller: Ghost(controller) }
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
    vdc: Arc<Vdc>,
    task_spec: TaskSpec,
    task: VTaskId,
    Tracked(vdc_state): Tracked<&mut VdcState>,
    Tracked(conc_state): Tracked<&mut ConcurrentRtState>,
    body: F,
)
    requires
        forall|view: &TaskStore<S>| body.requires((view,)),
        vdc.state_matches(*old(vdc_state)),
        !old(vdc_state).is_closed(),
        task.controller() == vdc.id(),
        old(vdc_state).allocated_task_ids().contains(task.id()),
        !log_task_ids(old(vdc_state).log()).contains(task.id()),
        obj_versions_match_registered_view(old(vdc_state).registered(), task_spec.view()),
        forall|obj: ObjId|
            #![auto]
            obj_versions_access_set(task_spec.view()).contains(obj) && old(
                vdc_state,
            ).registered().contains_key(obj) ==> old(vdc_state).registered()[obj].value
                < MAX_VERSION,
        old(conc_state).wf(),
        forall|obj: ObjId|
            #![auto]
            obj_versions_access_set(task_spec.view()).contains(obj) ==> old(
                conc_state,
            ).invariants@.contains_key(obj),
        genesis_auth_ids_agree(*old(vdc_state), old(conc_state).invariants@, task_spec.view()),
    ensures
        vdc.state_matches(*vdc_state),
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
        conc_state.wf(),
        conc_state.invariants@ == old(conc_state).invariants@,
        conc_state.terminal_permits@ == old(conc_state).terminal_permits@,
{
    let task_id: TaskId = task.get_id();
    let registration = register_task_concurrent(
        &vdc,
        &task_spec,
        task,
        Tracked(vdc_state),
        Tracked(conc_state),
    );
    let obj_versions = task_spec.into_vec();
    pool.submit_detached(
        move ||
            {
                LocalFuture::new(
                    run_registered_task_concurrent(
                        store,
                        vdc,
                        task_id,
                        obj_versions,
                        registration,
                        body,
                    ),
                )
            },
    );
}

/// Harvest one object's terminal permit at quiescence.
///
/// After the controller closes, wait for the last task's permit and retain it in `conc_state`.
/// The handoff protocol establishes the permit's object, version, and authority identity.
pub fn harvest_terminal_permit(
    vdc: &Vdc,
    obj: ObjId,
    terminal: SeqNum,
    Tracked(vdc_state): Tracked<&mut VdcState>,
    Tracked(conc_state): Tracked<&mut ConcurrentRtState>,
)
    requires
        vdc.state_matches(*old(vdc_state)),
        old(vdc_state).is_closed(),
        !old(vdc_state).harvested().contains(obj),
        old(vdc_state).registered().contains_key(obj),
        old(vdc_state).registered()[obj] == terminal,
        old(conc_state).wf(),
        old(conc_state).invariants@.contains_key(obj),
        // Collect from the same object authority used during registration.
        old(vdc_state).auth_ids().contains_key(obj),
        old(vdc_state).auth_ids()[obj] == old(conc_state).invariants@[obj].constant().1,
    ensures
        vdc.state_matches(*vdc_state),
        vdc_state.is_closed(),
        vdc_state.registered() == old(vdc_state).registered(),
        vdc_state.log() == old(vdc_state).log(),
        vdc_state.allocated_task_ids() == old(vdc_state).allocated_task_ids(),
        vdc_state.completed() == old(vdc_state).completed(),
        vdc_state.auth_ids() == old(vdc_state).auth_ids(),
        vdc_state.harvested() == old(vdc_state).harvested().insert(obj),
        conc_state.wf(),
        conc_state.invariants@ == old(conc_state).invariants@,
        conc_state.terminal_permits@.dom() == old(conc_state).terminal_permits@.dom().insert(obj),
        forall|o: ObjId|
            #![auto]
            o != obj && old(conc_state).terminal_permits@.contains_key(o)
                ==> conc_state.terminal_permits@.contains_key(o) && conc_state.terminal_permits@[o]
                == old(conc_state).terminal_permits@[o],
        conc_state.terminal_permits@.contains_key(obj),
        conc_state.terminal_permits@[obj].version() == terminal,
{
    let ghost auth_ids = invariant_auth_ids(old(conc_state).invariants@);
    let (cell, take_cap) = vdc.take_terminal_cell(
        obj,
        terminal,
        Ghost(auth_ids),
        Tracked(vdc_state),
    );
    let Tracked(permit) = super::pool::block_on(cell.wait_and_take(take_cap));
    proof {
        conc_state.terminal_permits.borrow_mut().tracked_insert(obj, permit);
        assert forall|o: ObjId| #![auto] conc_state.terminal_permits@.contains_key(o) implies {
            &&& conc_state.terminal_permits@[o].wf()
            &&& conc_state.terminal_permits@[o].obj == o
            &&& conc_state.invariants@.contains_key(o)
            &&& conc_state.terminal_permits@[o].auth_id == conc_state.invariants@[o].constant().1
        } by {
            if o != obj {
                assert(old(conc_state).terminal_permits@.contains_key(o));
            }
        }
        assert(conc_state.terminal_permits@.dom() =~= old(
            conc_state,
        ).terminal_permits@.dom().insert(obj));
    }
}

/// One task's dependency cells and verified invariant handles.
struct ConcurrentTaskRegistration {
    exec_bundle: VerifiedRtExecHandleBundle,
    task_invariants: Ghost<IMap<ObjId, Arc<ObjInvariant>>>,
    task_invariant_handles: Tracked<Seq<Arc<ObjInvariant>>>,
}

impl ConcurrentTaskRegistration {
    /// Registration binds every cell and capability to this task's objects and authorities.
    spec fn wf(self, obj_versions: Seq<(ObjId, SeqNum)>) -> bool {
        &&& task_spec_well_formed(obj_versions)
        &&& forall|obj: ObjId|
            #![auto]
            obj_versions_access_set(obj_versions).contains(obj)
                ==> self.task_invariants@.contains_key(obj)
                && self.task_invariants@[obj].constant().0 == obj
        &&& self.task_invariant_handles@ == task_invariant_seq(self.task_invariants@, obj_versions)
        &&& prior_cells_align_with_slots_and_auth(
            self.exec_bundle.prior_cells@,
            prior_slot_seq(obj_versions),
            invariant_auth_ids(self.task_invariants@),
        )
        &&& cells_align_with_slots_and_auth(
            self.exec_bundle.next_cells@,
            next_slot_seq(obj_versions),
            invariant_auth_ids(self.task_invariants@),
        )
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

pub open spec fn invariant_auth_ids(invariants: IMap<ObjId, Arc<ObjInvariant>>) -> IMap<
    ObjId,
    AuthorityId,
> {
    IMap::new(|obj: ObjId| invariants.contains_key(obj), |obj: ObjId| invariants[obj].constant().1)
}

/// Each accessed object uses the authority recorded when the controller was initialized.
/// Registration requires this agreement before using the controller's stored cells.
pub open spec fn genesis_auth_ids_agree(
    st: VdcState,
    invariants: IMap<ObjId, Arc<ObjInvariant>>,
    obj_versions: Seq<(ObjId, SeqNum)>,
) -> bool {
    forall|obj: ObjId|
        #![auto]
        obj_versions_access_set(obj_versions).contains(obj) ==> st.auth_ids().contains_key(obj)
            && invariants.contains_key(obj) && st.auth_ids()[obj] == invariants[obj].constant().1
}

pub open spec fn task_invariant_seq(
    invariants: IMap<ObjId, Arc<ObjInvariant>>,
    obj_versions: Seq<(ObjId, SeqNum)>,
) -> Seq<Arc<ObjInvariant>>
    recommends
        forall|obj: ObjId|
            obj_versions_access_set(obj_versions).contains(obj) ==> invariants.contains_key(obj),
{
    Seq::new(obj_versions.len(), |i: int| invariants[obj_versions[i].0])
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
proof fn materialize_task_invariant_seq(
    obj_versions: Seq<(ObjId, SeqNum)>,
    tracked invariants: &IMap<ObjId, Arc<ObjInvariant>>,
) -> (tracked result: Seq<Arc<ObjInvariant>>)
    requires
        forall|obj: ObjId|
            obj_versions_access_set(obj_versions).contains(obj) ==> invariants.contains_key(obj),
    ensures
        result == task_invariant_seq(*invariants, obj_versions),
    decreases obj_versions.len(),
{
    if obj_versions.len() == 0 {
        Seq::<Arc<ObjInvariant>>::tracked_empty()
    } else {
        let prefix = obj_versions.take(obj_versions.len() - 1);
        let tracked mut result = materialize_task_invariant_seq(prefix, invariants);
        let tracked last = invariants.tracked_borrow(
            obj_versions[obj_versions.len() - 1].0,
        ).clone();
        result.tracked_push(last);
        assert(obj_versions == prefix.push(obj_versions[obj_versions.len() - 1]));
        assert(task_invariant_seq(*invariants, obj_versions) == task_invariant_seq(
            *invariants,
            prefix,
        ).push(invariants[obj_versions[obj_versions.len() - 1].0]));
        result
    }
}

fn publish_successor_cells(
    cells: &Vec<Arc<AuthorityCell>>,
    Tracked(publish_caps_in): Tracked<Seq<AuthorityProtocol::publish_cap>>,
    Tracked(phases_in): Tracked<Seq<AuthorityProtocol::phase>>,
    advanced: PermitList,
)
    requires
        cells.len() == publish_caps_in.len(),
        cells.len() == phases_in.len(),
        cells.len() == advanced.view().len(),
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
            0 <= i < cells.len() ==> advanced.view()[i].wf() && advanced.view()[i].obj
                == cells@[i].slot().0 && advanced.view()[i].version() == cells@[i].slot().1
                && advanced.view()[i].auth_id == cells@[i].auth_id(),
{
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
}

fn register_task_concurrent(
    vdc: &Vdc,
    task_spec: &TaskSpec,
    task: VTaskId,
    Tracked(vdc_state): Tracked<&mut VdcState>,
    Tracked(conc_state): Tracked<&mut ConcurrentRtState>,
) -> (result: ConcurrentTaskRegistration)
    requires
        vdc.state_matches(*old(vdc_state)),
        !old(vdc_state).is_closed(),
        task.controller() == vdc.id(),
        old(vdc_state).allocated_task_ids().contains(task.id()),
        !log_task_ids(old(vdc_state).log()).contains(task.id()),
        obj_versions_match_registered_view(old(vdc_state).registered(), task_spec.view()),
        forall|obj: ObjId|
            #![auto]
            obj_versions_access_set(task_spec.view()).contains(obj) && old(
                vdc_state,
            ).registered().contains_key(obj) ==> old(vdc_state).registered()[obj].value
                < MAX_VERSION,
        old(conc_state).wf(),
        forall|obj: ObjId|
            #![auto]
            obj_versions_access_set(task_spec.view()).contains(obj) ==> old(
                conc_state,
            ).invariants@.contains_key(obj),
        genesis_auth_ids_agree(*old(vdc_state), old(conc_state).invariants@, task_spec.view()),
    ensures
        vdc.state_matches(*vdc_state),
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
        conc_state.wf(),
        conc_state.invariants@ == old(conc_state).invariants@,
        conc_state.terminal_permits@ == old(conc_state).terminal_permits@,
        result.wf(task_spec.view()),
        result.task_invariants@ == old(conc_state).invariants@,
{
    let ghost invariants = conc_state.invariants@;
    let ghost auth_ids = invariant_auth_ids(invariants);
    proof {
        use_type_invariant(task_spec);
    }
    let exec_bundle = vdc.register_task_bundle_with_state(
        task,
        task_spec,
        Ghost(auth_ids),
        Tracked(vdc_state),
    );
    let tracked task_invariant_handles = materialize_task_invariant_seq(
        task_spec.view(),
        conc_state.invariants.borrow(),
    );
    let result = ConcurrentTaskRegistration {
        exec_bundle,
        task_invariants: Ghost(invariants),
        task_invariant_handles: Tracked(task_invariant_handles),
    };
    proof {
        lemma_next_slot_seq_len(task_spec.view());
        assert forall|i: int|
            #![auto]
            0 <= i < task_spec.view().len() implies auth_ids.contains_key(
            next_slot_seq(task_spec.view())[i].0,
        ) by {
            lemma_next_slot_seq_entry(task_spec.view(), i);
            assert(obj_versions_access_set(task_spec.view()).contains(task_spec.view()[i].0));
        }
    }
    result
}

async fn run_registered_task_concurrent<
    S: CommitStore + 'static,
    F: FnOnce(&TaskStore<S>) -> (T, Vec<(ObjId, S::Value)>) + Send + 'static,
    T: Send + 'static,
>(
    store: Arc<StoreHandle<S, ReadWrite>>,
    vdc: Arc<Vdc>,
    task_id: TaskId,
    obj_versions: Vec<(ObjId, SeqNum)>,
    registration: ConcurrentTaskRegistration,
    body: F,
) -> (result: (T, Tracked<TaskCompletion>))
    requires
        forall|view: &TaskStore<S>| body.requires((view,)),
        registration.wf(obj_versions@),
    ensures
        result.1@.task_id() == task_id,
        result.1@.controller() == vdc.id(),
{
    let ConcurrentTaskRegistration {
        exec_bundle,
        task_invariants: Ghost(task_invariants),
        task_invariant_handles: Tracked(task_invariant_handles),
    } = registration;
    let ghost auth_ids = invariant_auth_ids(task_invariants);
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
                #![auto]
                0 <= k < prior_cells.len() ==> prior_cells@[k].slot() == prior_slot_seq(
                    obj_versions@,
                )[k] && prior_cells@[k].auth_id() == auth_ids[prior_slot_seq(obj_versions@)[k].0],
            // Collected permits cover the suffix in task order.
            forall|k: int|
                #![auto]
                0 <= k < prior_permits.len() ==> prior_permits[k].wf() && prior_permits[k].obj
                    == prior_slot_seq(obj_versions@)[remaining as int + k].0
                    && prior_permits[k].version() == prior_slot_seq(obj_versions@)[remaining as int
                    + k].1 && prior_permits[k].auth_id == auth_ids[prior_slot_seq(
                    obj_versions@,
                )[remaining as int + k].0],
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
                assert(obj_versions@[k].0 != obj_versions@[remaining - 1].0);
            }
        }
        let Tracked(permit) = prior_cells[remaining - 1].wait_and_take(Tracked(token)).await ;
        proof {
            prior_permits.tracked_insert(0, permit);
        }
        remaining -= 1;
    }

    // Remove predecessor entries after acquiring all permits.
    if prior_cells.len() > 0 {
        vdc.remove_prior(&obj_versions, &prior_cells, Tracked(&prior_permits));
    }
    // Hold all permits while the body reads and returns its writes.

    let view = TaskStore::new(&*store, &obj_versions);
    let (value, write_data) = body(&view);
    if !writes_within_access(&write_data, &obj_versions) {
        reject_access();
    }
    let permits = PermitList { len: obj_versions.len(), permits: Tracked(prior_permits) };
    let ghost old_permits = permits.view();
    proof {
        assert forall|i: int|
            #![trigger old_permits[i].obj]
            #![trigger obj_versions@[i].0]
            0 <= i < obj_versions.len() implies {
            &&& old_permits[i].obj == obj_versions@[i].0
            &&& old_permits[i].version() == obj_versions@[i].1
            &&& old_permits[i].auth_id == task_invariants[obj_versions@[i].0].constant().1
        } by {
            lemma_prior_slot_seq_entry_obj(obj_versions@, i);
            assert(obj_versions_access_set(obj_versions@).contains(obj_versions@[i].0));
        }
        assert(permits.objs() =~= write_data_objs(obj_versions@));
        assert forall|i: int| #![auto] 0 <= i < permits.len implies {
            &&& old_permits[i].obj == task_invariant_handles[i].constant().0
            &&& old_permits[i].auth_id == task_invariant_handles[i].constant().1
        } by {
            assert(obj_versions_access_set(obj_versions@).contains(obj_versions@[i].0));
        }
    }
    let (advanced, _store_witness) = commit_effects(
        &*store,
        task_id,
        &write_data,
        Tracked(task_invariant_handles),
        permits,
    );

    proof {
        lemma_next_slot_seq_len(obj_versions@);
        assert forall|i: int| #![auto] 0 <= i < next_cells.len() implies {
            &&& advanced.view()[i].wf()
            &&& advanced.view()[i].obj == next_cells@[i].slot().0
            &&& advanced.view()[i].version() == next_cells@[i].slot().1
            &&& advanced.view()[i].auth_id == next_cells@[i].auth_id()
        } by {
            lemma_next_slot_seq_entry(obj_versions@, i);
        }
    }
    publish_successor_cells(&next_cells, Tracked(publish_caps), Tracked(phases), advanced);
    (value, Tracked(TaskCompletion { task_id, controller: vdc.id() }))
}

} // verus!
