use core::sync::atomic::{AtomicU64, Ordering};
use std::sync::Arc;
use std::vec::Vec;

use super::registration::{
    lemma_next_slot_seq_entry, lemma_next_slot_seq_len, lemma_next_slot_seq_unique,
    lemma_prior_slot_seq_entry, lemma_prior_slot_seq_entry_obj, lemma_prior_slot_seq_unique,
    lemma_registered_match_entry_at_or_after_initial, next_slot_seq, obj_versions_access_set,
    obj_versions_match_registered_view, prior_slot_seq, registered_version_from_view,
    registered_view_after_verified_rt_registration,
    registered_view_after_verified_rt_registration_fn, task_spec_well_formed, unique_obj_ids,
    TaskSpec,
};
use crate::framework::permissions::AccessPermit;
use crate::framework::spec::sequential::{
    access_count, lemma_last_accessor, lemma_seq_exec_version_is_access_count, log_task_ids,
    log_well_formed, sequential_execution, Transaction,
};
use crate::framework::types::*;
use crate::verified_rt::authority_cell::{AuthorityCell, PriorCell, PriorToken};
use crate::verified_rt::authority_protocol::AuthorityProtocol;
use vstd::imap::IMap;
use vstd::iset::ISet;
use vstd::prelude::*;
use vstd::seq::Seq;

verus! {

/// Opaque, consumable allocation token belonging to one controller.
pub struct VTaskId {
    id: u64,
    controller: Ghost<int>,
}

impl VTaskId {
    pub closed spec fn id(&self) -> u64 {
        self.id
    }

    pub closed spec fn controller(&self) -> int {
        self.controller@
    }

    pub fn get_id(&self) -> (id: u64)
        ensures
            id == self.id(),
    {
        self.id
    }
}

/// Synchronous versioned dependency controller.
///
/// Thread-safe: the slot map uses `DashMap` (sharded concurrent map) for
/// fine-grained locking. Tasks touching different objects contend on
/// different shards.
struct AuthorityCellEntry {
    cell: Arc<AuthorityCell>,
    publish_cap: Option<Tracked<AuthorityProtocol::publish_cap>>,
    /// The cell's `phase` token, stored alongside `publish_cap` (same owner: the
    /// publisher).  Taken together with `publish_cap` when a task claims this
    /// cell as one of its *next* (successor) cells.
    phase: Option<Tracked<AuthorityProtocol::phase>>,
    take_cap: Option<Tracked<AuthorityProtocol::take_cap>>,
}

/// Versioned dependency controller with verified lifecycle and trusted map operations.
#[verifier::external_body]
pub struct Vdc {
    map: dashmap::DashMap<(u64, u64), AuthorityCellEntry, crate::framework::fxhash::FxBuildHasher>,
    initial_version: u64,
    next_id: AtomicU64,
}

/// Exclusively owned registration history and lifecycle state for one `Vdc`.
/// Registration, completion, and final refinement reasoning over this state are verified.
///
/// Compared to the prior design, `pending_take_caps` has been removed.
/// The SM tokens (`AuthorityProtocol::take_cap` / `publish_cap`) distributed
/// by `register_handles_primitive` provide direct cell–token linking without
/// requiring a coordinator-side capability map.
pub tracked struct VdcState {
    ghost controller: int,
    ghost closed: bool,
    ghost harvested: ISet<ObjId>,
    ghost registered: IMap<ObjId, SeqNum>,
    ghost log: Seq<Transaction>,
    ghost completed: ISet<TaskId>,
    ghost allocated_task_ids: ISet<TaskId>,
    /// The authority id recorded for each object at genesis publish time.
    ///
    /// This pins the `Ghost(auth_ids)` discipline of the trusted primitives:
    /// `register_task_bundle_with_state` and `take_terminal_cell` require the
    /// caller-supplied `auth_ids` map to agree with this recorded map, so no
    /// verified caller can obtain a trusted auth-id claim about an object's
    /// cells that differs from the ids its cells were actually created with
    /// (e.g. by pairing the VDC with a second, freshly-minted
    /// `ConcurrentRtState`).
    ghost auth_ids: IMap<ObjId, AuthorityId>,
}

impl VdcState {
    /// The next registered access consumes the reference prefix's version.
    pub(crate) proof fn lemma_registered_input_version(self, obj: ObjId)
        requires
            self.history_wf(),
        ensures
            registered_version_from_view(self.registered(), obj) == sequential_execution(
                self.log(),
            ).get_version(obj),
            match crate::framework::spec::sequential::last_accessor(self.log(), obj) {
                None => registered_version_from_view(self.registered(), obj).value
                    == INITIAL_VERSION,
                Some(p) => registered_version_from_view(self.registered(), obj).value
                    == INITIAL_VERSION + access_count(self.log().take(p), obj) + 1,
            },
    {
        lemma_last_accessor(self.log(), obj);
        lemma_seq_exec_version_is_access_count(self.log(), obj);
    }

    pub closed spec fn completed(self) -> ISet<TaskId> {
        self.completed
    }

    /// Consume evidence produced after the worker applies effects and publishes.
    pub(crate) proof fn record_completion(
        tracked &mut self,
        tracked done: crate::verified_rt::task::TaskCompletion,
    )
        requires
            old(self).history_wf(),
            done.controller() == old(self).controller(),
            log_task_ids(old(self).log()).contains(done.task_id()),
        ensures
            self.history_wf(),
            self.controller() == old(self).controller(),
            self.is_closed() == old(self).is_closed(),
            self.harvested() == old(self).harvested(),
            self.registered() == old(self).registered(),
            self.log() == old(self).log(),
            self.allocated_task_ids() == old(self).allocated_task_ids(),
            self.auth_ids() == old(self).auth_ids(),
            self.completed() == old(self).completed().insert(done.task_id()),
    {
        self.completed = self.completed.insert(done.task_id());
    }

    /// Tasks and their access sets, in registration order.
    pub closed spec fn log(self) -> Seq<Transaction> {
        self.log
    }

    /// Each object advances one version per logged access, and task IDs cannot repeat.
    pub open spec fn history_wf(self) -> bool {
        &&& self.completed().subset_of(log_task_ids(self.log()))
        &&& log_well_formed(self.log())
        &&& log_task_ids(self.log()).subset_of(self.allocated_task_ids())
        &&& forall|obj: ObjId|
            #![trigger access_count(self.log(), obj)]
            INITIAL_VERSION + access_count(self.log(), obj) <= MAX_VERSION && (
            self.registered().contains_key(obj) <==> access_count(self.log(), obj) > 0) && (
            self.registered().contains_key(obj) ==> self.registered()[obj].value == INITIAL_VERSION
                + access_count(self.log(), obj))
    }

    pub closed spec fn is_closed(self) -> bool {
        self.closed
    }

    pub closed spec fn harvested(self) -> ISet<ObjId> {
        self.harvested
    }

    pub closed spec fn controller(self) -> int {
        self.controller
    }

    pub closed spec fn registered(self) -> IMap<ObjId, SeqNum> {
        self.registered
    }

    pub closed spec fn allocated_task_ids(self) -> ISet<TaskId> {
        self.allocated_task_ids
    }

    pub closed spec fn auth_ids(self) -> IMap<ObjId, AuthorityId> {
        self.auth_ids
    }
}

/// Concrete cell pair returned by one verified-runtime registration.
///
/// Cap fields now carry SM-generated tokens (`AuthorityProtocol::take_cap` /
/// `publish_cap`) rather than the fabricable ghost structs used previously.
pub(crate) struct VerifiedRtExecHandleBundle {
    pub prior_cells: Vec<PriorCell>,
    pub next_cells: Vec<Arc<AuthorityCell>>,
    pub prior_take_caps: Tracked<Seq<AuthorityProtocol::take_cap>>,
    pub next_publish_caps: Tracked<Seq<AuthorityProtocol::publish_cap>>,
    /// The `phase` token for each next cell, paired positionally with
    /// `next_publish_caps`.  The publisher flips it `Pending → Ready` in
    /// `do_publish` and relays it through the cell's `GhostOneShot`.
    pub next_phases: Tracked<Seq<AuthorityProtocol::phase>>,
}

pub(crate) open spec fn slot_set(slots: Seq<(ObjId, SeqNum)>) -> ISet<(ObjId, SeqNum)> {
    ISet::new(|slot: (ObjId, SeqNum)| exists|i: int| 0 <= i < slots.len() && slots[i] == slot)
}

impl Vdc {
    /// Create the controller and its sole mutable history capability together.
    #[verifier::external_body]
    pub fn new() -> (result: (Self, Tracked<VdcState>))
        ensures
            result.0.state_matches(result.1@),
            !result.1@.is_closed(),
            result.1@.harvested() == ISet::<ObjId>::empty(),
            result.1@.registered() == IMap::<ObjId, SeqNum>::empty(),
            result.1@.log() == Seq::<Transaction>::empty(),
            result.1@.completed() == ISet::<TaskId>::empty(),
            result.1@.allocated_task_ids() == ISet::<TaskId>::empty(),
            result.1@.auth_ids() == IMap::<ObjId, AuthorityId>::empty(),
    {
        (
            Vdc {
                map: dashmap::DashMap::with_hasher(crate::framework::fxhash::FxBuildHasher),
                initial_version: INITIAL_VERSION,
                next_id: AtomicU64::new(0),
            },
            Tracked::assume_new(),
        )
    }

    /// Stable identity only: evolving history lives exclusively in `state`.
    pub uninterp spec fn id(&self) -> int;

    pub open spec fn state_matches(&self, state: VdcState) -> bool {
        &&& self.id() == state.controller()
        &&& state.history_wf()
        &&& (!state.is_closed() ==> state.harvested() == ISet::<ObjId>::empty())
        &&& forall|obj: ObjId| #[trigger]
            state.registered().contains_key(obj) ==> state.registered()[obj].value > INITIAL_VERSION
    }

    /// Allocate without wraparound. Exhaustion leaves the history unchanged.
    #[verifier::external_body]
    pub fn next_task_id_with_state(&self, Tracked(state): Tracked<&mut VdcState>) -> (result:
        Option<VTaskId>)
        requires
            self.state_matches(*old(state)),
            !old(state).is_closed(),
        ensures
            self.state_matches(*state),
            !state.is_closed(),
            state.registered() == old(state).registered(),
            state.log() == old(state).log(),
            state.completed() == old(state).completed(),
            state.auth_ids() == old(state).auth_ids(),
            match result {
                Some(task) => task.controller() == self.id() && !old(
                    state,
                ).allocated_task_ids().contains(task.id()) && state.allocated_task_ids() == old(
                    state,
                ).allocated_task_ids().insert(task.id()),
                None => state.allocated_task_ids() == old(state).allocated_task_ids(),
            },
    {
        self.next_id.fetch_update(
            Ordering::Relaxed,
            Ordering::Relaxed,
            |id| id.checked_add(1),
        ).ok().map(|id| VTaskId { id, controller: Ghost::assume_new() })
    }

    /// Fused slot computation + cell lookup + SM cap distribution.
    ///
    /// Iterates `obj_versions` once, computing prior/next slots inline and
    /// looking up or creating the corresponding `AuthorityCell`s.  Returns
    /// the cells and the matching SM one-shot tokens:
    /// * Prior cells  →  `take_cap` tokens (one per prior slot)
    /// * Next cells   →  `publish_cap` tokens (one per next slot)
    ///
    /// # Trust
    ///
    /// `external_body`: the `DashMap` interaction, `AuthorityCell::new` cap
    /// distribution, and storage of unclaimed caps alongside the cell entry
    /// are all managed internally.  The postconditions assert token–cell
    /// instance-ID linking, which is a trusted claim replacing the 600-line
    /// `pending_take_caps` apparatus.
    ///
    /// # Cap-availability contract
    ///
    /// The `slot_aligned_with_registered` precondition below (each
    /// `obj_versions[i].1 == registered_version_from_view(registered_before,
    /// obj_versions[i].0)`) makes the internal `Option::take()` calls on
    /// `publish_cap` / `take_cap` formally unreachable for any Verus-verified
    /// caller:
    ///
    /// * Prior slot `(obj, seq)`: at this point `registered[obj] == seq`, so
    ///   no earlier task has claimed `take_cap` on `(obj, seq)` (that would
    ///   have advanced `registered[obj]` past `seq`).
    /// * Next slot `(obj, seq + 1)`: again `registered[obj] == seq`, so no
    ///   earlier task has claimed `publish_cap` on `(obj, seq + 1)` (that
    ///   would have advanced `registered[obj]` to `seq + 1`).
    ///
    /// The `.expect()` sites below are therefore defensive runtime checks on
    /// a Verus-enforced contract, not silent DAG-misuse landmines.
    #[verifier::external_body]
    fn register_handles_primitive(
        &self,
        task: VTaskId,
        obj_versions: &Vec<(ObjId, SeqNum)>,
        Ghost(auth_ids): Ghost<IMap<ObjId, AuthorityId>>,
        Tracked(state): Tracked<&VdcState>,
    ) -> (result: (
        Vec<PriorCell>,
        Vec<Arc<AuthorityCell>>,
        Tracked<Seq<AuthorityProtocol::take_cap>>,
        Tracked<Seq<AuthorityProtocol::publish_cap>>,
        Tracked<Seq<AuthorityProtocol::phase>>,
    ))
        requires
            self.state_matches(*state),
            !state.is_closed(),
            task.controller() == self.id(),
            state.allocated_task_ids().contains(task.id()),
            forall|obj: ObjId|
                #![auto]
                obj_versions_access_set(obj_versions@).contains(obj)
                    ==> state.auth_ids().contains_key(obj) && state.auth_ids()[obj]
                    == auth_ids[obj],
            unique_obj_ids(obj_versions@),
            forall|obj: ObjId|
                #![auto]
                obj_versions_access_set(obj_versions@).contains(obj) ==> auth_ids.contains_key(obj),
            forall|i: int|
                #![auto]
                0 <= i < obj_versions@.len() ==> obj_versions@[i].1.value < MAX_VERSION,
            // Cap-availability contract: each slot we're about to claim sits
            // at the current `registered` head, so no earlier task has
            // consumed the corresponding one-shot caps.  See the doc block
            // above for the full argument.
            forall|i: int|
                #![auto]
                0 <= i < obj_versions@.len() ==> obj_versions@[i].1 == registered_version_from_view(
                    state.registered(),
                    obj_versions@[i].0,
                ),
            forall|obj: ObjId|
                #![auto]
                state.registered().contains_key(obj) ==> state.registered()[obj].value
                    >= INITIAL_VERSION,
        ensures
    // Prior cells

            result.0.len() == prior_slot_seq(obj_versions@).len(),
            forall|i: int|
                #![auto]
                0 <= i < result.0.len() ==> result.0[i].slot() == prior_slot_seq(obj_versions@)[i],
            forall|i: int|
                #![auto]
                0 <= i < result.0.len() ==> result.0[i].auth_id() == auth_ids[prior_slot_seq(
                    obj_versions@,
                )[i].0],
            // Next cells
            result.1.len() == next_slot_seq(obj_versions@).len(),
            forall|i: int|
                #![auto]
                0 <= i < result.1.len() ==> result.1[i].slot() == next_slot_seq(obj_versions@)[i],
            forall|i: int|
                #![auto]
                0 <= i < result.1.len() ==> result.1[i].auth_id() == auth_ids[next_slot_seq(
                    obj_versions@,
                )[i].0],
            // Take caps linked to prior cells
            result.2@.len() == result.0.len(),
            forall|i: int|
                #![auto]
                0 <= i < result.0.len() ==> result.0[i].accepts(
                    PriorToken::Predecessor(result.2@[i]),
                ),
            // Publish caps linked to next cells
            result.3@.len() == result.1.len(),
            forall|i: int|
                #![auto]
                0 <= i < result.1.len() ==> result.3@[i].instance_id() == result.1[i].inst_id(),
            // Phase tokens linked to next cells, each still Pending (not yet published).
            result.4@.len() == result.1.len(),
            forall|i: int|
                #![auto]
                0 <= i < result.1.len() ==> result.4@[i].instance_id() == result.1[i].inst_id()
                    && result.4@[i].value() is Pending,
    {
        let _ = task;
        let mut prior_cells: Vec<PriorCell> = Vec::new();
        let mut next_cells: Vec<Arc<AuthorityCell>> = Vec::with_capacity(obj_versions.len());
        let tracked mut prior_take_caps = Seq::<AuthorityProtocol::take_cap>::tracked_empty();
        let tracked mut next_publish_caps = Seq::<AuthorityProtocol::publish_cap>::tracked_empty();
        let tracked mut next_phases = Seq::<AuthorityProtocol::phase>::tracked_empty();

        for (obj_id, seq_num) in obj_versions {
            // IMPORTANT: a DashMap `entry`/`or_insert_with` guard holds a write
            // lock on the slot's shard until it is dropped. The prior slot
            // `(obj, v)` and the next slot `(obj, v + 1)` can hash to the SAME
            // shard, so we must release the prior guard before locking the next
            // one — otherwise the registering thread re-enters the same shard
            // RwLock and self-deadlocks. Each entry access is therefore scoped.
            // All slots have prior cells; initial-version cells are pre-published at init time.
            {
                let mut prior_entry = self.map.entry((obj_id.id, seq_num.value)).or_insert_with(
                    ||
                        {
                            let (cell, pub_cap, phase, take_cap) = AuthorityCell::new(
                                *obj_id,
                                *seq_num,
                                Ghost(auth_ids[*obj_id]),
                            );
                            AuthorityCellEntry {
                                cell: Arc::new(cell),
                                publish_cap: Some(pub_cap),
                                phase: Some(phase),
                                take_cap: Some(take_cap),
                            }
                        },
                );
                prior_cells.push(PriorCell::Predecessor(prior_entry.cell.clone()));
                let taken_take_cap = prior_entry.take_cap.take().expect(
                    "take_cap missing: violates cap-availability precondition \
                     (registered_version_from_view == obj_versions[i].1)",
                );
                proof {
                    let Tracked(take_cap) = taken_take_cap;
                    prior_take_caps.tracked_push(take_cap);
                }
            }

            let next_seq = SeqNum { value: seq_num.value + 1 };
            {
                let mut next_entry = self.map.entry((obj_id.id, next_seq.value)).or_insert_with(
                    ||
                        {
                            let (cell, pub_cap, phase, take_cap) = AuthorityCell::new(
                                *obj_id,
                                next_seq,
                                Ghost(auth_ids[*obj_id]),
                            );
                            AuthorityCellEntry {
                                cell: Arc::new(cell),
                                publish_cap: Some(pub_cap),
                                phase: Some(phase),
                                take_cap: Some(take_cap),
                            }
                        },
                );
                next_cells.push(next_entry.cell.clone());
                let taken_pub_cap = next_entry.publish_cap.take().expect(
                    "publish_cap missing: violates cap-availability precondition \
                     (registered_version_from_view == obj_versions[i].1)",
                );
                let taken_phase = next_entry.phase.take().expect(
                    "phase missing: violates cap-availability precondition \
                     (registered_version_from_view == obj_versions[i].1)",
                );
                proof {
                    let Tracked(pub_cap) = taken_pub_cap;
                    next_publish_caps.tracked_push(pub_cap);
                    let Tracked(phase) = taken_phase;
                    next_phases.tracked_push(phase);
                }
            }
        }

        (
            prior_cells,
            next_cells,
            Tracked(prior_take_caps),
            Tracked(next_publish_caps),
            Tracked(next_phases),
        )
    }

    /// Store a genesis cell (already published) plus its `take_cap` into the
    /// DashMap so the first task touching `obj` can `wait_and_take` it.
    ///
    /// # Trust
    ///
    /// `external_body`: pure DashMap storage of an already-created cell and its
    /// take token.  Makes **no** ghost-routing claim beyond preserving
    /// the exclusive history; the cell and `take_cap` linkage were
    /// established by the verified `pre_publish_initial_cells` orchestration.
    #[verifier::external_body]
    fn store_genesis_cell(
        &self,
        obj_id: ObjId,
        cell: AuthorityCell,
        Tracked(take_cap): Tracked<AuthorityProtocol::take_cap>,
        Tracked(state): Tracked<&VdcState>,
    )
        requires
            self.state_matches(*state),
            !state.is_closed(),
            !state.auth_ids().contains_key(obj_id),
            cell.slot() == (obj_id, SeqNum { value: INITIAL_VERSION }),
            take_cap.instance_id() == cell.inst_id(),
    {
        let _ = self.map.insert(
            (obj_id.id, INITIAL_VERSION),
            AuthorityCellEntry {
                cell: Arc::new(cell),
                publish_cap: None,
                phase: None,
                take_cap: Some(Tracked(take_cap)),
            },
        );
    }

    /// Pre-publish one `(obj, INITIAL_VERSION)` cell per object so that
    /// initial-version prior slots are acquired through `wait_and_take`
    /// like any other slot.  Must be called once at init time before any
    /// tasks are spawned.
    ///
    /// This performs a **real genesis publish**: for each object it creates the
    /// cell, runs the verified `do_publish` (via `publish_permit`) depositing the
    /// genuine initial `AccessPermit` and relaying the `Ready` phase token through
    /// the cell's channel, then stores the cell + `take_cap` (DashMap insert is
    /// the only trusted step, isolated in `store_genesis_cell`).  The real chain
    /// starts here.
    pub fn pre_publish_initial_cells(
        &self,
        init_objs: &Vec<ObjId>,
        Tracked(initial_permits): Tracked<IMap<ObjId, AccessPermit>>,
        Tracked(state): Tracked<&mut VdcState>,
    )
        requires
            self.state_matches(*old(state)),
            !old(state).is_closed(),
            forall|a: int, b: int|
                #![auto]
                0 <= a < b < init_objs@.len() ==> init_objs@[a] != init_objs@[b],
            forall|i: int|
                #![auto]
                0 <= i < init_objs@.len() ==> initial_permits.contains_key(init_objs@[i])
                    && initial_permits[init_objs@[i]].obj == init_objs@[i]
                    && initial_permits[init_objs@[i]].version().value == INITIAL_VERSION
                    && initial_permits[init_objs@[i]].wf(),
            // Genesis is once-per-object: nothing may already be recorded.
            forall|i: int|
                #![auto]
                0 <= i < init_objs@.len() ==> !old(state).auth_ids().contains_key(init_objs@[i]),
        ensures
            self.state_matches(*state),
            !state.is_closed(),
            state.registered() == old(state).registered(),
            state.log() == old(state).log(),
            state.allocated_task_ids() == old(state).allocated_task_ids(),
            state.completed() == old(state).completed(),
            // The recorded authority ids: exactly the genesis permits' ids.
            forall|i: int|
                #![auto]
                0 <= i < init_objs@.len() ==> state.auth_ids().contains_key(init_objs@[i])
                    && state.auth_ids()[init_objs@[i]] == initial_permits[init_objs@[i]].auth_id,
            forall|o: ObjId|
                #![auto]
                old(state).auth_ids().contains_key(o) ==> state.auth_ids().contains_key(o)
                    && state.auth_ids()[o] == old(state).auth_ids()[o],
            forall|o: ObjId|
                #![auto]
                state.auth_ids().contains_key(o) <==> (old(state).auth_ids().contains_key(o)
                    || exists|i: int| 0 <= i < init_objs@.len() && init_objs@[i] == o),
    {
        let tracked mut permits = initial_permits;
        let ghost permits0 = initial_permits;
        let mut i: usize = 0;
        while i < init_objs.len()
            invariant
                self.state_matches(*state),
                !state.is_closed(),
                state.registered() == old(state).registered(),
                state.log() == old(state).log(),
                state.allocated_task_ids() == old(state).allocated_task_ids(),
                state.completed() == old(state).completed(),
                0 <= i <= init_objs@.len(),
                forall|a: int, b: int|
                    #![auto]
                    0 <= a < b < init_objs@.len() ==> init_objs@[a] != init_objs@[b],
                forall|k: int|
                    #![auto]
                    0 <= k < init_objs@.len() ==> !old(state).auth_ids().contains_key(
                        init_objs@[k],
                    ),
                forall|k: int|
                    #![auto]
                    i <= k < init_objs@.len() ==> permits.contains_key(init_objs@[k])
                        && permits[init_objs@[k]] == permits0[init_objs@[k]]
                        && permits[init_objs@[k]].obj == init_objs@[k]
                        && permits[init_objs@[k]].version().value == INITIAL_VERSION
                        && permits[init_objs@[k]].wf(),
                // Recorded so far: the first i objects, at their permit's id.
                forall|k: int|
                    #![auto]
                    0 <= k < i ==> state.auth_ids().contains_key(init_objs@[k])
                        && state.auth_ids()[init_objs@[k]] == permits0[init_objs@[k]].auth_id,
                forall|o: ObjId|
                    #![auto]
                    old(state).auth_ids().contains_key(o) ==> state.auth_ids().contains_key(o)
                        && state.auth_ids()[o] == old(state).auth_ids()[o],
                forall|o: ObjId|
                    #![auto]
                    state.auth_ids().contains_key(o) <==> (old(state).auth_ids().contains_key(o)
                        || exists|k: int| 0 <= k < i && init_objs@[k] == o),
            decreases init_objs@.len() - i,
        {
            let obj_id = init_objs[i];
            let initial_seq = SeqNum { value: INITIAL_VERSION };
            let ghost auth_id_g = permits[obj_id].auth_id;
            let (cell, Tracked(pub_cap), Tracked(phase), Tracked(take_cap)) = AuthorityCell::new(
                obj_id,
                initial_seq,
                Ghost(auth_id_g),
            );
            let tracked permit = permits.tracked_remove(obj_id);
            cell.publish_permit(Tracked(pub_cap), Tracked(phase), Tracked(permit));
            self.store_genesis_cell(obj_id, cell, Tracked(take_cap), Tracked(&*state));
            proof {
                state.auth_ids = state.auth_ids.insert(obj_id, auth_id_g);
                // Removing `init_objs[i]` leaves every later (distinct) key intact.
                assert forall|k: int|
                    #![auto]
                    i + 1 <= k < init_objs@.len() implies permits.contains_key(init_objs@[k]) by {
                    assert(init_objs@[i as int] != init_objs@[k]);
                }
            }
            i += 1;
        }
    }

    /// Register the task, record its access set, and return the cells its worker uses.
    pub(crate) fn register_task_bundle_with_state(
        &self,
        task: VTaskId,
        task_spec: &TaskSpec,
        Ghost(auth_ids): Ghost<IMap<ObjId, AuthorityId>>,
        Tracked(state): Tracked<&mut VdcState>,
    ) -> (result: VerifiedRtExecHandleBundle)
        requires
            self.state_matches(*old(state)),
            !old(state).is_closed(),
            task.controller() == self.id(),
            old(state).allocated_task_ids().contains(task.id()),
            !log_task_ids(old(state).log()).contains(task.id()),
            obj_versions_match_registered_view(old(state).registered(), task_spec.view()),
            forall|obj: ObjId|
                #![auto]
                obj_versions_access_set(task_spec.view()).contains(obj) ==> auth_ids.contains_key(
                    obj,
                ),
            // The supplied auth-id map must agree with the ids recorded at
            // genesis; this is what backs the primitive's trusted claim that
            // returned cells route to `auth_ids[obj]`.
            forall|obj: ObjId| #[trigger]
                obj_versions_access_set(task_spec.view()).contains(obj) ==> old(
                    state,
                ).auth_ids().contains_key(obj) && old(state).auth_ids()[obj] == auth_ids[obj],
            forall|obj: ObjId|
                #![auto]
                obj_versions_access_set(task_spec.view()).contains(obj) && old(
                    state,
                ).registered().contains_key(obj) ==> old(state).registered()[obj].value
                    < MAX_VERSION,
        ensures
            self.state_matches(*state),
            !state.is_closed(),
            state.allocated_task_ids() == old(state).allocated_task_ids(),
            state.completed() == old(state).completed(),
            state.auth_ids() == old(state).auth_ids(),
            state.log() == old(state).log().push(
                Transaction {
                    task_id: task.id(),
                    access_set: obj_versions_access_set(task_spec.view()),
                },
            ),
            registered_view_after_verified_rt_registration(
                old(state).registered(),
                state.registered(),
                task_spec.view(),
            ),
            result.prior_cells.len() == prior_slot_seq(task_spec.view()).len(),
            result.next_cells.len() == next_slot_seq(task_spec.view()).len(),
            result.prior_take_caps@.len() == result.prior_cells.len(),
            result.next_publish_caps@.len() == result.next_cells.len(),
            forall|i: int|
                #![auto]
                0 <= i < result.prior_cells.len() ==> result.prior_cells[i].slot()
                    == prior_slot_seq(task_spec.view())[i],
            forall|i: int|
                #![auto]
                0 <= i < result.prior_cells.len() ==> result.prior_cells[i].slot().1
                    == sequential_execution(old(state).log()).get_version(
                    result.prior_cells[i].slot().0,
                ),
            forall|i: int|
                #![auto]
                0 <= i < result.prior_cells.len() ==> result.prior_cells[i].auth_id()
                    == auth_ids[prior_slot_seq(task_spec.view())[i].0],
            forall|i: int|
                #![auto]
                0 <= i < result.next_cells.len() ==> result.next_cells[i].slot() == next_slot_seq(
                    task_spec.view(),
                )[i],
            forall|i: int|
                #![auto]
                0 <= i < result.next_cells.len() ==> result.next_cells[i].auth_id()
                    == auth_ids[next_slot_seq(task_spec.view())[i].0],
            forall|i: int|
                #![auto]
                0 <= i < result.prior_cells.len() ==> result.prior_cells[i].accepts(
                    PriorToken::Predecessor(result.prior_take_caps@[i]),
                ),
            forall|i: int|
                #![auto]
                0 <= i < result.next_cells.len() ==> result.next_publish_caps@[i].instance_id()
                    == result.next_cells[i].inst_id(),
            result.next_phases@.len() == result.next_cells.len(),
            forall|i: int|
                #![auto]
                0 <= i < result.next_cells.len() ==> result.next_phases@[i].instance_id()
                    == result.next_cells[i].inst_id() && result.next_phases@[i].value() is Pending,
    {
        proof {
            use_type_invariant(task_spec);
        }
        let ghost task_id = task.id();
        let ghost old_log = state.log();
        let ghost old_registered = state.registered();
        let ghost access = obj_versions_access_set(task_spec.view());
        let obj_versions = task_spec.as_vec();
        proof {
            // Discharge the cap-availability precondition of
            // `register_handles_primitive`: each obj_versions entry must
            // sit at the current registered head.  Follows per-index from
            // `lemma_registered_match_entry_at_or_after_initial` given
            // `obj_versions_match_registered_view` and
            // `task_spec.well_formed()` (both in hand).
            assert forall|i: int| #![auto] 0 <= i < obj_versions@.len() implies obj_versions@[i].1
                == registered_version_from_view(old(state).registered(), obj_versions@[i].0) by {
                lemma_registered_match_entry_at_or_after_initial(
                    old(state).registered(),
                    obj_versions@,
                    i,
                );
            }
        }
        let (
            prior_cells,
            next_cells,
            Tracked(prior_take_caps),
            Tracked(next_publish_caps),
            Tracked(next_phases),
        ) = self.register_handles_primitive(task, obj_versions, Ghost(auth_ids), Tracked(&*state));
        proof {
            assert forall|i: int|
                0 <= i < prior_cells.len() implies #[trigger] prior_cells[i].slot().1
                == sequential_execution(old_log).get_version(prior_cells[i].slot().0) by {
                lemma_prior_slot_seq_entry(task_spec.view(), i);
                lemma_registered_match_entry_at_or_after_initial(
                    old_registered,
                    task_spec.view(),
                    i,
                );
                state.lemma_registered_input_version(prior_cells[i].slot().0);
            }
        }
        // Record the task and advance the versions of every object in its access set.
        proof {
            state.registered = registered_view_after_verified_rt_registration_fn(
                old_registered,
                task_spec.view(),
            );
            let txn = Transaction { task_id, access_set: access };
            state.log = old_log.push(txn);
            assert(state.registered().dom() =~= old_registered.dom().union(access));
            assert(state.log().drop_last() == old_log);
            assert(state.log().last() == txn);
            // Add this task ID without changing the earlier entries.
            assert(log_task_ids(state.log()) =~= log_task_ids(old_log).insert(task_id)) by {
                assert forall|tid: TaskId| #[trigger]
                    log_task_ids(state.log()).contains(tid) <==> log_task_ids(old_log).contains(tid)
                        || tid == task_id by {
                    if log_task_ids(state.log()).contains(tid) {
                        let i = choose|i: int|
                            0 <= i < state.log().len() && #[trigger] state.log()[i].task_id == tid;
                        if i < old_log.len() {
                            assert(old_log[i].task_id == tid);
                        }
                    } else if log_task_ids(old_log).contains(tid) {
                        let i = choose|i: int|
                            0 <= i < old_log.len() && #[trigger] old_log[i].task_id == tid;
                        assert(state.log()[i].task_id == tid);
                    } else if tid == task_id {
                        assert(state.log()[old_log.len() as int].task_id == tid);
                    }
                }
            }
            // This task's ID is absent from earlier log entries.
            assert(log_well_formed(state.log())) by {
                assert forall|i: int, j: int|
                    #![auto]
                    0 <= i < j < state.log().len() implies state.log()[i].task_id
                    != state.log()[j].task_id by {
                    if j == old_log.len() {
                        assert(log_task_ids(old_log).contains(old_log[i].task_id));
                    }
                }
            }
            // Each declared object gains one version, including read-only accesses.
            assert forall|obj: ObjId|
                #![trigger access_count(state.log(), obj)]
                INITIAL_VERSION + access_count(state.log(), obj) <= MAX_VERSION && (
                state.registered().contains_key(obj) <==> access_count(state.log(), obj) > 0) && (
                state.registered().contains_key(obj) ==> state.registered()[obj].value
                    == INITIAL_VERSION + access_count(state.log(), obj)) by {
                assert(access_count(state.log(), obj) == access_count(old_log, obj)
                    + if access.contains(obj) {
                    1nat
                } else {
                    0nat
                });
            }
        }
        VerifiedRtExecHandleBundle {
            prior_cells,
            next_cells,
            prior_take_caps: Tracked(prior_take_caps),
            next_publish_caps: Tracked(next_publish_caps),
            next_phases: Tracked(next_phases),
        }
    }

    /// End registration permanently before extracting any terminal capability.
    /// This does not wait for workers; harvest may block until final publication.
    pub proof fn close(&self, tracked state: &mut VdcState)
        requires
            self.state_matches(*old(state)),
            !old(state).is_closed(),
        ensures
            self.state_matches(*state),
            state.is_closed(),
            state.registered() == old(state).registered(),
            state.log() == old(state).log(),
            state.allocated_task_ids() == old(state).allocated_task_ids(),
            state.completed() == old(state).completed(),
            state.auth_ids() == old(state).auth_ids(),
            state.harvested() == ISet::<ObjId>::empty(),
    {
        state.closed = true;
        assert forall|obj: ObjId| #[trigger]
            state.registered().contains_key(obj) implies state.registered()[obj].value
            > INITIAL_VERSION by {
            assert(old(state).registered().contains_key(obj));
        }
    }

    /// Consume a terminal slot once, after registration is closed.
    ///
    /// Trusted DashMap retrieval: the exclusive history guarantees that the
    /// slot exists, belongs to this authority, and has not been claimed.
    #[verifier::external_body]
    pub fn take_terminal_cell(
        &self,
        obj_id: ObjId,
        seq_num: SeqNum,
        Ghost(auth_ids): Ghost<IMap<ObjId, AuthorityId>>,
        Tracked(state): Tracked<&mut VdcState>,
    ) -> (result: (Arc<AuthorityCell>, Tracked<AuthorityProtocol::take_cap>))
        requires
            self.state_matches(*old(state)),
            old(state).is_closed(),
            !old(state).harvested().contains(obj_id),
            old(state).registered().contains_key(obj_id),
            old(state).registered()[obj_id] == seq_num,
            auth_ids.contains_key(obj_id),
            old(state).auth_ids().contains_key(obj_id),
            old(state).auth_ids()[obj_id] == auth_ids[obj_id],
        ensures
            self.state_matches(*state),
            state.is_closed(),
            state.registered() == old(state).registered(),
            state.log() == old(state).log(),
            state.allocated_task_ids() == old(state).allocated_task_ids(),
            state.completed() == old(state).completed(),
            state.auth_ids() == old(state).auth_ids(),
            state.harvested() == old(state).harvested().insert(obj_id),
            result.0.slot() == (obj_id, seq_num),
            result.0.auth_id() == auth_ids[obj_id],
            result.1@.instance_id() == result.0.inst_id(),
    {
        let mut entry = self.map.get_mut(&(obj_id.id, seq_num.value)).expect(
            "terminal cell missing: harvest ran before the object's last registration",
        );
        let cell = entry.cell.clone();
        let take_cap = entry.take_cap.take().expect("terminal take_cap already harvested");
        drop(entry);
        (cell, take_cap)
    }

    /// Cleanup requires ownership of each cell's exact object/version authority.
    /// The concrete identity check makes foreign-controller cells a no-op.
    #[verifier::external_body]
    pub(crate) fn remove_prior(
        &self,
        obj_versions: &Vec<(ObjId, SeqNum)>,
        cells: &Vec<PriorCell>,
        Tracked(permits): Tracked<&Seq<AccessPermit>>,
    )
        requires
            obj_versions.len() == cells.len(),
            cells.len() == permits.len(),
            forall|i: int|
                #![auto]
                0 <= i < cells.len() ==> cells@[i].slot() == obj_versions@[i] && permits[i].wf()
                    && permits[i].obj == obj_versions@[i].0 && permits[i].version()
                    == obj_versions@[i].1 && permits[i].auth_id == cells@[i].auth_id(),
    {
        for ((obj_id, seq_num), cell) in obj_versions.iter().zip(cells.iter()) {
            if let PriorCell::Predecessor(cell) = cell {
                self.map.remove_if(
                    &(obj_id.id, seq_num.value),
                    |_, entry| Arc::ptr_eq(&entry.cell, cell),
                );
            }
        }
    }
}

} // verus!
