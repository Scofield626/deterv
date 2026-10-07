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
    lemma_registered_match_entry_at_or_after_initial, next_slot_seq, obj_versions_access_set,
    obj_versions_match_registered_view, prior_slot_seq, registered_version_from_view,
    registered_view_after_verified_rt_registration, task_spec_well_formed, TaskSpec, VTaskId, Vdc,
    VdcState, VerifiedRtExecHandleBundle,
};
use crate::framework::commit::{
    access_permit_seq_matches_invariants, access_permits_match_invariants,
    commit_effects_concurrent,
};
use crate::framework::permissions::{AccessPermit, AccessPermitList, ObjInvariant};
use crate::framework::spec::sequential::{log_task_ids, Transaction};
use crate::framework::store::{
    reject_access, write_data_objs, writes_within_access, CommitStore, ReadWrite, StoreHandle,
    StoreWitness, TaskStore,
};
use crate::framework::task::{TaskBody, TaskInputs, TaskOutput};
use crate::framework::types::*;
use vstd::imap::{group_imap_lemmas, IMap};
use vstd::prelude::*;
use vstd::seq::{group_seq_axioms, Seq};

verus! {

/// Evidence returned only after a worker has applied effects and published successors.
#[verifier::reject_recursive_types(V)]
pub tracked struct TaskCompletion<V> {
    ghost task_id: TaskId,
    ghost controller: int,
    ghost inputs: TaskInputs<V>,
    witness: StoreWitness<V>,
}

impl<V> TaskCompletion<V> {
    pub closed spec fn inputs(self) -> TaskInputs<V> {
        self.inputs
    }

    /// Exact batch passed to storage, retained in the application witness.
    pub closed spec fn writes(self) -> Seq<(ObjId, V)> {
        self.witness.writes()
    }

    pub closed spec fn task_id(self) -> TaskId {
        self.task_id
    }

    pub closed spec fn controller(self) -> int {
        self.controller
    }
}

#[verifier::reject_recursive_types(T)]
#[verifier::reject_recursive_types(V)]
pub struct TaskHandle<T, V> {
    handle: PoolHandle<(T, Tracked<TaskCompletion<V>>)>,
    task_id: Ghost<TaskId>,
    controller: Ghost<int>,
    contract: Ghost<spec_fn(TaskInputs<V>, TaskOutput<V, T>) -> bool>,
}

impl<T, V> TaskHandle<T, V> {
    pub closed spec fn accepts(&self, inputs: TaskInputs<V>, output: TaskOutput<V, T>) -> bool {
        (self.contract@)(inputs, output)
    }

    pub closed spec fn task_id(&self) -> TaskId {
        self.task_id@
    }

    pub closed spec fn controller(&self) -> int {
        self.controller@
    }

    pub closed spec fn wf(&self) -> bool {
        forall|out: (T, Tracked<TaskCompletion<V>>)| #[trigger]
            self.handle.predicate(out) ==> out.1@.task_id() == self.task_id() && out.1@.controller()
                == self.controller() && self.accepts(out.1@.inputs(), (out.0, out.1@.writes()))
    }

    pub fn join_with_completion(self) -> (result: Result<(T, Tracked<TaskCompletion<V>>), String>)
        requires
            self.wf(),
        ensures
            match result {
                Ok(out) => out.1@.task_id() == self.task_id() && out.1@.controller()
                    == self.controller() && self.accepts(out.1@.inputs(), (out.0, out.1@.writes())),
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

pub(crate) struct ConcurrentTaskRegistration {
    exec_bundle: VerifiedRtExecHandleBundle,
    task_invariants: Ghost<IMap<ObjId, Arc<ObjInvariant>>>,
}

pub open spec fn invariant_auth_ids(invariants: IMap<ObjId, Arc<ObjInvariant>>) -> IMap<
    ObjId,
    AuthorityId,
> {
    IMap::new(|obj: ObjId| invariants.contains_key(obj), |obj: ObjId| invariants[obj].constant().1)
}

/// The genesis-recorded authority ids agree with the ids carried by this
/// `ConcurrentRtState`'s invariants, for every object the task touches.
///
/// This is the discipline that keeps the trusted `Ghost(auth_ids)` claims of
/// the VDC primitives sound: a spawn or harvest may only pair a `Vdc`
/// with the `ConcurrentRtState` whose authority ids were recorded at genesis
/// (`register_initial_permissions`), never a foreign re-minted one.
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

pub(crate) open spec fn permits_align_with_obj_versions(
    permits: Seq<AccessPermit>,
    obj_versions: Seq<(ObjId, SeqNum)>,
    invariants: IMap<ObjId, Arc<ObjInvariant>>,
) -> bool {
    &&& permits.len() == obj_versions.len()
    &&& forall|i: int|
        #![trigger invariants.contains_key(obj_versions[i].0)]
        0 <= i < obj_versions.len() ==> invariants.contains_key(obj_versions[i].0)
            && invariants[obj_versions[i].0].constant().0 == obj_versions[i].0
    &&& forall|i: int| #![trigger permits[i].wf()] 0 <= i < permits.len() ==> permits[i].wf()
    &&& forall|i: int, j: int|
        #![auto]
        0 <= i < j < permits.len() ==> permits[i].obj != permits[j].obj
    &&& access_permit_seq_matches_invariants(task_invariant_seq(invariants, obj_versions), permits)
    &&& forall|i: int|
        #![trigger permits[i].version()]
        0 <= i < permits.len() ==> permits[i].version() == obj_versions[i].1
}

/// Cell-slot-auth alignment predicate (replaces old cells_align_with_auth_ids).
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

// ---------------------------------------------------------------------------
// Proof helpers (kept)
// ---------------------------------------------------------------------------
proof fn lemma_invariants_cover_obj_versions(
    obj_versions: Seq<(ObjId, SeqNum)>,
    invariants: IMap<ObjId, Arc<ObjInvariant>>,
)
    requires
        forall|i: int|
            #![auto]
            0 <= i < obj_versions.len() ==> invariants.contains_key(obj_versions[i].0)
                && invariants[obj_versions[i].0].constant().0 == obj_versions[i].0,
    ensures
        forall|obj: ObjId|
            #![auto]
            obj_versions_access_set(obj_versions).contains(obj) ==> invariants.contains_key(obj)
                && invariants[obj].constant().0 == obj,
{
    assert forall|obj: ObjId|
        #![auto]
        obj_versions_access_set(obj_versions).contains(obj) implies invariants.contains_key(obj)
        && invariants[obj].constant().0 == obj by {
        let i = choose|i: int| 0 <= i < obj_versions.len() && #[trigger] obj_versions[i].0 == obj;
        assert(invariants.contains_key(obj_versions[i].0));
        assert(invariants[obj_versions[i].0].constant().0 == obj_versions[i].0);
    }
}

proof fn lemma_task_invariant_seq_entry_matches_obj(
    obj_versions: Seq<(ObjId, SeqNum)>,
    invariants: IMap<ObjId, Arc<ObjInvariant>>,
    i: int,
)
    requires
        0 <= i < obj_versions.len(),
        forall|obj: ObjId|
            #![auto]
            obj_versions_access_set(obj_versions).contains(obj) ==> invariants.contains_key(obj)
                && invariants[obj].constant().0 == obj,
    ensures
        invariants.contains_key(obj_versions[i].0),
        task_invariant_seq(invariants, obj_versions)[i] == invariants[obj_versions[i].0],
        task_invariant_seq(invariants, obj_versions)[i].constant().0 == obj_versions[i].0,
{
    let obj = obj_versions[i].0;
    assert(obj_versions_access_set(obj_versions).contains(obj)) by {
        assert(exists|j: int| 0 <= j < obj_versions.len() && #[trigger] obj_versions[j].0 == obj);
    }
    assert(invariants.contains_key(obj) && invariants[obj].constant().0 == obj);
    assert(task_invariant_seq(invariants, obj_versions)[i] == invariants[obj]);
}

proof fn lemma_task_invariant_seq_entry_matches_auth_id(
    obj_versions: Seq<(ObjId, SeqNum)>,
    invariants: IMap<ObjId, Arc<ObjInvariant>>,
    i: int,
)
    requires
        0 <= i < obj_versions.len(),
        forall|obj: ObjId|
            #![auto]
            obj_versions_access_set(obj_versions).contains(obj) ==> invariants.contains_key(obj)
                && invariants[obj].constant().0 == obj,
    ensures
        invariants.contains_key(obj_versions[i].0),
        task_invariant_seq(invariants, obj_versions)[i] == invariants[obj_versions[i].0],
        task_invariant_seq(invariants, obj_versions)[i].constant().1 == invariant_auth_ids(
            invariants,
        )[obj_versions[i].0],
{
    let obj = obj_versions[i].0;
    lemma_task_invariant_seq_entry_matches_obj(obj_versions, invariants, i);
    assert(invariant_auth_ids(invariants).contains_key(obj));
    assert(invariant_auth_ids(invariants)[obj] == invariants[obj].constant().1);
}

proof fn lemma_permits_align_with_obj_versions_entry(
    permits: Seq<AccessPermit>,
    obj_versions: Seq<(ObjId, SeqNum)>,
    invariants: IMap<ObjId, Arc<ObjInvariant>>,
    i: int,
)
    requires
        permits_align_with_obj_versions(permits, obj_versions, invariants),
        0 <= i < permits.len(),
    ensures
        permits[i].wf(),
        invariants.contains_key(obj_versions[i].0),
        permits[i].obj == obj_versions[i].0,
        permits[i].auth_id == invariants[obj_versions[i].0].constant().1,
        permits[i].version() == obj_versions[i].1,
{
    lemma_invariants_cover_obj_versions(obj_versions, invariants);
    lemma_task_invariant_seq_entry_matches_obj(obj_versions, invariants, i);
    lemma_task_invariant_seq_entry_matches_auth_id(obj_versions, invariants, i);
    assert(permits[i].obj == task_invariant_seq(invariants, obj_versions)[i].constant().0);
    assert(permits[i].auth_id == task_invariant_seq(invariants, obj_versions)[i].constant().1);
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

// ---------------------------------------------------------------------------
// publish_successor_cells — simplified with instance-ID linking
// ---------------------------------------------------------------------------
fn publish_successor_cells(
    cells: &Vec<Arc<AuthorityCell>>,
    Tracked(publish_caps_in): Tracked<Seq<AuthorityProtocol::publish_cap>>,
    Tracked(phases_in): Tracked<Seq<AuthorityProtocol::phase>>,
    advanced: AccessPermitList,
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
    let AccessPermitList { len: _, permits: Tracked(mut permit_seq) } = advanced;
    let cell_len = cells.len();
    proof {
        broadcast use group_seq_axioms;

    }
    // Reverse iteration: each step processes cells[r - 1] and consumes the
    // last element of each tracked seq via `tracked_pop`. Popping from the
    // back preserves all remaining indices unchanged, so the loop invariant
    // carries over without a shift-proof.
    let mut r = cell_len;
    while r > 0
        invariant
            r <= cell_len,
            cell_len == cells.len(),
            publish_caps.len() == r,
            phases.len() == r,
            permit_seq.len() == r,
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
        decreases r,
    {
        let tracked cap;
        let tracked phase;
        let tracked permit;
        proof {
            cap = publish_caps.tracked_pop();
            phase = phases.tracked_pop();
            permit = permit_seq.tracked_pop();
        }
        cells[r - 1].publish_permit(Tracked(cap), Tracked(phase), Tracked(permit));
        r -= 1;
    }
}

// ---------------------------------------------------------------------------
// register_task_concurrent
// ---------------------------------------------------------------------------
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
        result.exec_bundle.prior_cells.len() == prior_slot_seq(task_spec.view()).len(),
        result.exec_bundle.next_cells.len() == next_slot_seq(task_spec.view()).len(),
        prior_cells_align_with_slots_and_auth(
            result.exec_bundle.prior_cells@,
            prior_slot_seq(task_spec.view()),
            invariant_auth_ids(old(conc_state).invariants@),
        ),
        cells_align_with_slots_and_auth(
            result.exec_bundle.next_cells@,
            next_slot_seq(task_spec.view()),
            invariant_auth_ids(old(conc_state).invariants@),
        ),
        result.exec_bundle.prior_take_caps@.len() == result.exec_bundle.prior_cells.len(),
        forall|i: int|
            #![auto]
            0 <= i < result.exec_bundle.prior_cells.len()
                ==> result.exec_bundle.prior_cells[i].accepts_input(
                result.exec_bundle.prior_take_caps@[i],
                result.exec_bundle.initial_permits@,
            ),
        result.exec_bundle.next_publish_caps@.len() == result.exec_bundle.next_cells.len(),
        forall|i: int|
            #![auto]
            0 <= i < result.exec_bundle.next_cells.len()
                ==> result.exec_bundle.next_publish_caps@[i].instance_id()
                == result.exec_bundle.next_cells[i].inst_id(),
        result.exec_bundle.next_phases@.len() == result.exec_bundle.next_cells.len(),
        forall|i: int|
            #![auto]
            0 <= i < result.exec_bundle.next_cells.len()
                ==> result.exec_bundle.next_phases@[i].instance_id()
                == result.exec_bundle.next_cells[i].inst_id()
                && result.exec_bundle.next_phases@[i].value() is Pending,
        result.task_invariants@ == old(conc_state).invariants@,
{
    let ghost old_conc_state = *conc_state;
    let ghost auth_ids = invariant_auth_ids(old_conc_state.invariants@);
    let ghost old_vdc_state = *vdc_state;
    proof {
        broadcast use group_imap_lemmas;
        // Bridge the genesis-agreement requires to the bundle registration's
        // pointwise precondition on `auth_ids` (= invariant_auth_ids of the
        // same invariants the predicate speaks about).

        assert(genesis_auth_ids_agree(old_vdc_state, old_conc_state.invariants@, task_spec.view()));
        assert forall|obj: ObjId|
            #![auto]
            obj_versions_access_set(task_spec.view()).contains(
                obj,
            ) implies vdc_state.auth_ids().contains_key(obj) && vdc_state.auth_ids()[obj]
            == auth_ids[obj] by {
            assert(old_vdc_state.auth_ids().contains_key(obj));
            assert(old_conc_state.invariants@.contains_key(obj));
            assert(old_vdc_state.auth_ids()[obj] == old_conc_state.invariants@[obj].constant().1);
            assert(auth_ids[obj] == old_conc_state.invariants@[obj].constant().1);
        }
    }
    let exec_bundle = vdc.register_task_bundle_with_state(
        task,
        task_spec,
        Ghost(auth_ids),
        Tracked(vdc_state),
    );
    let result = ConcurrentTaskRegistration {
        exec_bundle,
        task_invariants: Ghost(old_conc_state.invariants@),
    };
    proof {
        broadcast use group_imap_lemmas;
        // conc_state.wf() — invariants unchanged

        assert(conc_state.wf()) by {
            assert forall|obj: ObjId|
                #![auto]
                conc_state.invariants@.contains_key(
                    obj,
                ) implies conc_state.invariants@[obj].constant().0 == obj by {
                assert(old_conc_state.wf());
            }
        }
        // cells_align_with_slots_and_auth for prior cells
        assert(prior_cells_align_with_slots_and_auth(
            result.exec_bundle.prior_cells@,
            prior_slot_seq(task_spec.view()),
            auth_ids,
        )) by {
            assert(result.exec_bundle.prior_cells.len() == prior_slot_seq(task_spec.view()).len());
            assert forall|i: int|
                #![auto]
                0 <= i < result.exec_bundle.prior_cells.len()
                    ==> result.exec_bundle.prior_cells[i].slot() == prior_slot_seq(
                    task_spec.view(),
                )[i] && auth_ids.contains_key(prior_slot_seq(task_spec.view())[i].0)
                    && result.exec_bundle.prior_cells[i].auth_id() == auth_ids[prior_slot_seq(
                    task_spec.view(),
                )[i].0] by {
                if 0 <= i < result.exec_bundle.prior_cells.len() {
                    lemma_prior_slot_seq_entry_obj(task_spec.view(), i);
                }
            }
        }
        // cells_align_with_slots_and_auth for next cells
        assert(cells_align_with_slots_and_auth(
            result.exec_bundle.next_cells@,
            next_slot_seq(task_spec.view()),
            auth_ids,
        )) by {
            assert(result.exec_bundle.next_cells.len() == next_slot_seq(task_spec.view()).len());
            assert forall|i: int|
                #![auto]
                0 <= i < result.exec_bundle.next_cells.len()
                    ==> result.exec_bundle.next_cells[i].slot() == next_slot_seq(
                    task_spec.view(),
                )[i] && auth_ids.contains_key(next_slot_seq(task_spec.view())[i].0)
                    && result.exec_bundle.next_cells[i].auth_id() == auth_ids[next_slot_seq(
                    task_spec.view(),
                )[i].0] by {
                if 0 <= i < result.exec_bundle.next_cells.len() {
                    lemma_next_slot_seq_entry(task_spec.view(), i);
                    // next_slot_seq(...)[i].0 == task_spec.view()[i].0
                    assert(obj_versions_access_set(task_spec.view()).contains(
                        next_slot_seq(task_spec.view())[i].0,
                    )) by {
                        lemma_next_slot_seq_len(task_spec.view());
                        assert(task_spec.view()[i].0 == next_slot_seq(task_spec.view())[i].0);
                    }
                }
            }
        }
    }
    result
}

// ---------------------------------------------------------------------------
// run_registered_task_concurrent — new control flow
// ---------------------------------------------------------------------------
async fn run_registered_task_concurrent<
    S: CommitStore + 'static,
    F: TaskBody<S, T> + Send + 'static,
    T: Send + 'static,
>(
    store: Arc<StoreHandle<S, ReadWrite>>,
    vdc: Arc<Vdc>,
    task_id: TaskId,
    obj_versions: Vec<(ObjId, SeqNum)>,
    exec_bundle: VerifiedRtExecHandleBundle,
    task_invariants: Ghost<IMap<ObjId, Arc<ObjInvariant>>>,
    task_invariant_handles: Tracked<Seq<Arc<ObjInvariant>>>,
    body: F,
) -> (result: (T, Tracked<TaskCompletion<S::Value>>))
    requires
        forall|view: &TaskStore<S>| body.callable(view),
        task_spec_well_formed(obj_versions@),
        forall|obj: ObjId|
            #![auto]
            obj_versions_access_set(obj_versions@).contains(obj) ==> task_invariants@.contains_key(
                obj,
            ) && task_invariants@[obj].constant().0 == obj,
        task_invariant_handles@ == task_invariant_seq(task_invariants@, obj_versions@),
        forall|i: int|
            #![auto]
            0 <= i < obj_versions@.len() ==> obj_versions@[i].1.value >= INITIAL_VERSION,
        exec_bundle.prior_cells.len() == prior_slot_seq(obj_versions@).len(),
        exec_bundle.next_cells.len() == next_slot_seq(obj_versions@).len(),
        prior_cells_align_with_slots_and_auth(
            exec_bundle.prior_cells@,
            prior_slot_seq(obj_versions@),
            invariant_auth_ids(task_invariants@),
        ),
        cells_align_with_slots_and_auth(
            exec_bundle.next_cells@,
            next_slot_seq(obj_versions@),
            invariant_auth_ids(task_invariants@),
        ),
        exec_bundle.prior_take_caps@.len() == exec_bundle.prior_cells.len(),
        forall|i: int|
            #![auto]
            0 <= i < exec_bundle.prior_cells.len() ==> exec_bundle.prior_cells[i].accepts_input(
                exec_bundle.prior_take_caps@[i],
                exec_bundle.initial_permits@,
            ),
        exec_bundle.next_publish_caps@.len() == exec_bundle.next_cells.len(),
        forall|i: int|
            #![trigger exec_bundle.next_publish_caps@[i].instance_id()]
            0 <= i < exec_bundle.next_cells.len()
                ==> exec_bundle.next_publish_caps@[i].instance_id()
                == exec_bundle.next_cells[i].inst_id(),
        exec_bundle.next_phases@.len() == exec_bundle.next_cells.len(),
        forall|i: int|
            #![trigger exec_bundle.next_phases@[i].instance_id()]
            0 <= i < exec_bundle.next_cells.len() ==> exec_bundle.next_phases@[i].instance_id()
                == exec_bundle.next_cells[i].inst_id()
                && exec_bundle.next_phases@[i].value() is Pending,
    ensures
        result.1@.task_id() == task_id,
        result.1@.controller() == vdc.id(),
        body.accepts(result.1@.inputs(), (result.0, result.1@.writes())),
{
    let ghost task_invariants = task_invariants@;
    let Tracked(task_invariant_handles) = task_invariant_handles;
    let ghost auth_ids = invariant_auth_ids(task_invariants);
    let VerifiedRtExecHandleBundle {
        prior_cells,
        next_cells,
        prior_take_caps: Tracked(mut prior_take_caps_seq),
        initial_permits: Tracked(mut initial_permits),
        next_publish_caps: Tracked(next_publish_caps_seq),
        next_phases: Tracked(next_phases_seq),
    } = exec_bundle;

    // --- Step 1: collect prior access permits via wait_and_take ---
    //
    // Reverse iteration: each step consumes the last cap via `tracked_pop`
    // (no input shift), processes `prior_cells[r - 1]`, and prepends the
    // resulting permit to `prior_permits_ghost` so that the accumulated seq
    // stays in forward positional order.
    let tracked mut prior_permits_ghost: Seq<AccessPermit>;
    proof {
        prior_permits_ghost = Seq::<AccessPermit>::tracked_empty();
        broadcast use group_seq_axioms;

    }
    let mut r = prior_cells.len();
    while r > 0
        invariant
            r <= prior_cells.len(),
            prior_take_caps_seq.len() == r,
            task_spec_well_formed(obj_versions@),
            prior_cells.len() == obj_versions.len(),
            prior_permits_ghost.len() == prior_cells.len() - r,
            forall|k: int|
                #![auto]
                0 <= k < prior_take_caps_seq.len() ==> prior_cells@[k].accepts_input(
                    prior_take_caps_seq[k],
                    initial_permits,
                ),
            // Prior cells alignment (const)
            forall|k: int|
                #![auto]
                0 <= k < prior_cells.len() ==> prior_cells@[k].slot() == prior_slot_seq(
                    obj_versions@,
                )[k] && prior_cells@[k].auth_id() == auth_ids[prior_slot_seq(obj_versions@)[k].0],
            // Collected permits: slots [r, prior_cells.len()) filled in forward order.
            forall|k: int|
                #![auto]
                0 <= k < prior_permits_ghost.len() ==> prior_permits_ghost[k].wf()
                    && prior_permits_ghost[k].obj == prior_slot_seq(obj_versions@)[r as int + k].0
                    && prior_permits_ghost[k].version() == prior_slot_seq(obj_versions@)[r as int
                    + k].1 && prior_permits_ghost[k].auth_id == auth_ids[prior_slot_seq(
                    obj_versions@,
                )[r as int + k].0],
        decreases r,
    {
        let tracked token;
        proof {
            let ghost previous_initial = initial_permits;
            let ghost previous_caps = prior_take_caps_seq;
            let tracked cap = prior_take_caps_seq.tracked_pop();
            token =
            match &prior_cells@[r - 1] {
                PriorCell::Initial(ids) => PriorToken::Initial(
                    initial_permits.tracked_remove(ids@.0),
                ),
                PriorCell::Predecessor(_) => PriorToken::Predecessor(cap.tracked_unwrap()),
            };
            assert forall|k: int| #![auto] 0 <= k < r - 1 implies prior_cells@[k].accepts_input(
                prior_take_caps_seq[k],
                initial_permits,
            ) by {
                assert(prior_cells@[k].accepts_input(previous_caps[k], previous_initial));
                lemma_prior_slot_seq_entry_obj(obj_versions@, k);
                lemma_prior_slot_seq_entry_obj(obj_versions@, r - 1);
                assert(obj_versions@[k].0 != obj_versions@[r - 1].0);
            }
        }
        let Tracked(permit) = prior_cells[r - 1].wait_and_take(Tracked(token)).await ;
        proof {
            prior_permits_ghost.tracked_insert(0, permit);
        }
        r -= 1;
    }

    // --- Step 2: remove prior entries from VDC ---
    if prior_cells.len() > 0 {
        vdc.remove_prior(&obj_versions, &prior_cells, Tracked(&prior_permits_ghost));
    }
    // --- Step 3: establish ownership before constructing the task facade ---
    // Initial and predecessor permissions retain the same positional order:
    // prior_slot_seq == obj_versions, so the collected permits
    // cover every entry in obj_versions order — no assembly needed.

    let tracked permit_seq = prior_permits_ghost;
    proof {
        // Prove permits_align_with_obj_versions(permit_seq, obj_versions@, task_invariants)
        lemma_invariants_cover_obj_versions(obj_versions@, task_invariants);
        assert forall|obj: ObjId|
            #![auto]
            obj_versions_access_set(obj_versions@).contains(obj) implies auth_ids[obj]
            == task_invariants[obj].constant().1 by {}
        // seq length matches
        assert(permit_seq.len() == obj_versions@.len());
        // uniqueness: permits[i].obj == obj_versions@[i].0, distinct by task_spec_well_formed
        assert forall|i: int, j: int|
            #![auto]
            0 <= i < j < permit_seq.len() implies permit_seq[i].obj != permit_seq[j].obj by {
            assert(permit_seq[i].obj == obj_versions@[i].0);
            assert(permit_seq[j].obj == obj_versions@[j].0);
            assert(obj_versions@[i].0.id != obj_versions@[j].0.id);
        }
        // access_permit_seq_matches_invariants
        assert(access_permit_seq_matches_invariants(
            task_invariant_seq(task_invariants, obj_versions@),
            permit_seq,
        )) by {
            assert forall|k: int| #![auto] 0 <= k < permit_seq.len() implies permit_seq[k].obj
                == task_invariant_seq(task_invariants, obj_versions@)[k].constant().0
                && permit_seq[k].auth_id == task_invariant_seq(
                task_invariants,
                obj_versions@,
            )[k].constant().1 by {
                lemma_task_invariant_seq_entry_matches_obj(obj_versions@, task_invariants, k);
                lemma_task_invariant_seq_entry_matches_auth_id(obj_versions@, task_invariants, k);
                assert(permit_seq[k].obj == obj_versions@[k].0);
                assert(permit_seq[k].auth_id == auth_ids[obj_versions@[k].0]);
            }
        }
        assert(permits_align_with_obj_versions(permit_seq, obj_versions@, task_invariants));
    }

    // Package the declared permits and establish the commit preconditions.
    let permits = AccessPermitList { len: obj_versions.len(), permits: Tracked(permit_seq) };
    let ghost old_permits = permits.view();
    proof {
        assert(permits_align_with_obj_versions(old_permits, obj_versions@, task_invariants));
        assert(permits.wf()) by {
            assert(permits.len == permits.view().len());
            assert forall|i: int|
                #![auto]
                0 <= i < permits.view().len() ==> permits.view()[i].wf() by {
                if 0 <= i < permits.view().len() {
                    lemma_permits_align_with_obj_versions_entry(
                        old_permits,
                        obj_versions@,
                        task_invariants,
                        i,
                    );
                }
            }
            assert forall|i: int, j: int|
                #![auto]
                0 <= i < j < permits.view().len() ==> permits.view()[i].obj
                    != permits.view()[j].obj by {}
        }
        assert(permits.no_overflow()) by {
            assert forall|i: int|
                #![auto]
                0 <= i < permits.view().len() implies permits.view()[i].version().value
                < MAX_VERSION by {
                if 0 <= i < permits.view().len() {
                    lemma_permits_align_with_obj_versions_entry(
                        old_permits,
                        obj_versions@,
                        task_invariants,
                        i,
                    );
                    assert(obj_versions@[i].1.value < MAX_VERSION);
                }
            }
        }
        assert(task_invariant_handles == task_invariant_seq(task_invariants, obj_versions@));
        assert(access_permit_seq_matches_invariants(
            task_invariant_seq(task_invariants, obj_versions@),
            old_permits,
        ));
        assert(access_permits_match_invariants(task_invariant_handles, permits));
    }
    proof {
        assert(permits.objs() =~= write_data_objs(obj_versions@)) by {
            assert forall|obj: ObjId| #[trigger]
                permits.objs().contains(obj) <==> write_data_objs(obj_versions@).contains(obj) by {
                if permits.objs().contains(obj) {
                    let i = choose|i: int|
                        0 <= i < permits.view().len() && #[trigger] permits.view()[i].obj == obj;
                    assert(obj_versions@[i].0 == obj);
                } else if write_data_objs(obj_versions@).contains(obj) {
                    let i = choose|i: int|
                        0 <= i < obj_versions@.len() && #[trigger] obj_versions@[i].0 == obj;
                    assert(permits.view()[i].obj == obj);
                }
            }
        }
    }
    // --- Step 4: invoke the task while borrowing all declared permits ---
    let view = TaskStore::new(&*store, &obj_versions, Tracked(&permits));
    let ghost inputs = view.inputs();
    let (value, write_data) = body.run(&view);
    if !writes_within_access(&write_data, &obj_versions) {
        reject_access();
    }
    // The returned `StoreWitness` is the proof-side reflection of the physical
    // write: it can only originate from `store.apply` inside the commit, so
    // deleting the physical write is no longer invisible to verification. Its
    // value guarantee is local to this application. The separate semantic
    // induction is documented in docs/task-semantics.md.

    let (advanced, Tracked(store_witness)) = commit_effects_concurrent(
        &*store,
        task_id,
        &write_data,
        Tracked(task_invariant_handles),
        permits,
    );

    // --- Step 6: prove advanced permits match next_cells, then publish ---
    proof {
        lemma_next_slot_seq_len(obj_versions@);
        assert(advanced.view().len() == next_slot_seq(obj_versions@).len());
        // advanced[i].obj == obj_versions@[i].0 == next_slot_seq(...)[i].0
        assert forall|i: int|
            #![auto]
            0 <= i < next_cells.len() ==> advanced.view()[i].wf() && advanced.view()[i].obj
                == next_cells@[i].slot().0 && advanced.view()[i].version()
                == next_cells@[i].slot().1 && advanced.view()[i].auth_id
                == next_cells@[i].auth_id() by {
            if 0 <= i < next_cells.len() {
                lemma_permits_align_with_obj_versions_entry(
                    old_permits,
                    obj_versions@,
                    task_invariants,
                    i,
                );
                lemma_next_slot_seq_entry(obj_versions@, i);
                assert(advanced.view()[i].obj == old_permits[i].obj);
                assert(old_permits[i].obj == obj_versions@[i].0);
                assert(next_slot_seq(obj_versions@)[i].0 == obj_versions@[i].0);
                assert(next_cells@[i].slot() == next_slot_seq(obj_versions@)[i]);
                assert(advanced.view()[i].version() == old_permits[i].version().next_spec());
                assert(advanced.view()[i].auth_id == old_permits[i].auth_id);
                assert(old_permits[i].auth_id == task_invariants[obj_versions@[i].0].constant().1);
                assert(next_cells@[i].auth_id() == auth_ids[next_slot_seq(obj_versions@)[i].0]);
                assert(next_slot_seq(obj_versions@)[i].0 == obj_versions@[i].0);
            }
        }
        assert(advanced.view().len() == next_cells.len());
        // Phase tokens stayed aligned with next cells (carried from the bundle).
        assert forall|i: int|
            #![auto]
            0 <= i < next_cells.len() implies next_phases_seq[i].instance_id()
            == next_cells@[i].inst_id() && next_phases_seq[i].value() is Pending by {}
    }
    publish_successor_cells(
        &next_cells,
        Tracked(next_publish_caps_seq),
        Tracked(next_phases_seq),
        advanced,
    );
    (
        value,
        Tracked(TaskCompletion { task_id, controller: vdc.id(), inputs, witness: store_witness }),
    )
}

/// Register a task and enqueue its async lifecycle on a worker-local executor.
pub fn spawn_task<S: CommitStore + 'static, F: TaskBody<S, T> + Send + 'static, T: Send + 'static>(
    pool: &TrustedPool,
    store: Arc<StoreHandle<S, ReadWrite>>,
    vdc: Arc<Vdc>,
    task_spec: TaskSpec,
    task: VTaskId,
    Tracked(vdc_state): Tracked<&mut VdcState>,
    Tracked(conc_state): Tracked<&mut ConcurrentRtState>,
    body: F,
) -> (result: TaskHandle<T, S::Value>)
    requires
        forall|view: &TaskStore<S>| body.callable(view),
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
        forall|inputs: TaskInputs<S::Value>, output: TaskOutput<S::Value, T>| #[trigger]
            result.accepts(inputs, output) == body.accepts(inputs, output),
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
    proof {
        use_type_invariant(&task_spec);
    }
    let task_id: TaskId = task.get_id();
    let ConcurrentTaskRegistration { exec_bundle, task_invariants: Ghost(task_invariants) } =
        register_task_concurrent(&vdc, &task_spec, task, Tracked(vdc_state), Tracked(conc_state));
    proof {
        assert(vdc.state_matches(*vdc_state));
        assert forall|i: int|
            #![auto]
            0 <= i < task_spec.view().len() implies task_spec.view()[i].1.value
            >= INITIAL_VERSION by {
            lemma_registered_match_entry_at_or_after_initial(
                old(vdc_state).registered(),
                task_spec.view(),
                i,
            );
            assert(task_spec.view()[i].1 == registered_version_from_view(
                old(vdc_state).registered(),
                task_spec.view()[i].0,
            ));
        }
    }
    let tracked task_invariant_handles = materialize_task_invariant_seq(
        task_spec.view(),
        conc_state.invariants.borrow(),
    );
    let obj_versions = task_spec.into_vec();
    let store_clone = store.clone();
    let ghost controller = vdc.id();
    let ghost contract = |inputs: TaskInputs<S::Value>, output: TaskOutput<S::Value, T>|
        body.accepts(inputs, output);
    let worker = move || -> (future: LocalFuture<(T, Tracked<TaskCompletion<S::Value>>)>)
        ensures
            forall|out: (T, Tracked<TaskCompletion<S::Value>>)| #[trigger]
                future.predicate(out) ==> out.1@.task_id() == task_id && out.1@.controller()
                    == controller && contract(out.1@.inputs(), (out.0, out.1@.writes())),
        {
            LocalFuture::new(
                run_registered_task_concurrent(
                    store_clone,
                    vdc,
                    task_id,
                    obj_versions,
                    exec_bundle,
                    Ghost(task_invariants),
                    Tracked(task_invariant_handles),
                    body,
                ),
            )
        };
    let handle = pool.submit(worker);
    TaskHandle {
        handle,
        task_id: Ghost(task_id),
        controller: Ghost(controller),
        contract: Ghost(contract),
    }
}

/// Detached variant of [`spawn_task`].
///
/// Identical verified registration and ghost handoff, but submits the task via
/// `submit_detached` so the pool allocates **no per-task result channel** and
/// the caller retains no handle.
/// Callers provide any completion accounting they need.
/// Pool shutdown drains these tasks, including their commit and publication steps.
pub fn spawn_task_detached<
    S: CommitStore + 'static,
    F: TaskBody<S, T> + Send + 'static,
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
        forall|view: &TaskStore<S>| body.callable(view),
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
    proof {
        use_type_invariant(&task_spec);
    }
    let task_id: TaskId = task.get_id();
    let ConcurrentTaskRegistration { exec_bundle, task_invariants: Ghost(task_invariants) } =
        register_task_concurrent(&vdc, &task_spec, task, Tracked(vdc_state), Tracked(conc_state));
    proof {
        assert(vdc.state_matches(*vdc_state));
        assert forall|i: int|
            #![auto]
            0 <= i < task_spec.view().len() implies task_spec.view()[i].1.value
            >= INITIAL_VERSION by {
            lemma_registered_match_entry_at_or_after_initial(
                old(vdc_state).registered(),
                task_spec.view(),
                i,
            );
            assert(task_spec.view()[i].1 == registered_version_from_view(
                old(vdc_state).registered(),
                task_spec.view()[i].0,
            ));
        }
    }
    let tracked task_invariant_handles = materialize_task_invariant_seq(
        task_spec.view(),
        conc_state.invariants.borrow(),
    );
    let obj_versions = task_spec.into_vec();
    let store_clone = store.clone();
    pool.submit_detached(
        move ||
            {
                LocalFuture::new(
                    run_registered_task_concurrent(
                        store_clone,
                        vdc,
                        task_id,
                        obj_versions,
                        exec_bundle,
                        Ghost(task_invariants),
                        Tracked(task_invariant_handles),
                        body,
                    ),
                )
            },
    );
}

/// Harvest one object's terminal access permit at quiescence.
///
/// After all tasks have completed, each accessed object's terminal slot holds
/// a published `AccessPermit` that no task will ever take — no task has the
/// terminal slot as a *prior*. This step extracts the terminal cell and its
/// stored `take_cap` (trusted DashMap retrieval, `take_terminal_cell`) and
/// runs the **verified** `wait_and_take`, moving the permit into
/// `conc_state.terminal_permits`. The permit's `wf`/slot/version/`auth_id`
/// facts are proven from the SM invariants, not assumed.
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
        // The auth-id recorded at genesis must be the one this
        // ConcurrentRtState's invariant carries — rules out pairing the VDC
        // with a foreign (re-minted) state to launder a false auth-id claim.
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

} // verus!
