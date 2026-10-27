//! Verified registration history, completion accounting, and registration closure.
use std::sync::Arc;
use std::vec::Vec;

use super::cells::VerifiedRtExecHandleBundle;
use super::controller::{VTaskId, Vdc};
use super::registration::{
    lemma_next_slot_seq_entry, lemma_next_slot_seq_len, lemma_prior_slot_seq_entry,
    lemma_prior_slot_seq_entry_obj, lemma_registered_match_entry_at_or_after_initial,
    next_slot_seq, obj_versions_access_set, obj_versions_match_registered_view, prior_slot_seq,
    registered_version_from_view, registered_view_after_verified_rt_registration,
    registered_view_after_verified_rt_registration_fn, task_spec_well_formed, TaskSpec,
};
use crate::framework::permissions::Permit;
use crate::framework::spec::sequential::{
    access_count, last_accessor, lemma_last_accessor, lemma_seq_exec_version_is_access_count,
    log_task_ids, log_well_formed, sequential_execution, Transaction,
};
use crate::framework::types::*;
use crate::verified_rt::authority_cell::{cell_ids, AuthorityCell, Receipt};
use vstd::imap::IMap;
use vstd::iset::ISet;
use vstd::prelude::*;
use vstd::seq::Seq;

verus! {

/// Exclusively owned registration history and lifecycle state for one `Vdc`.
/// Registration, completion, and final refinement reasoning over this state are verified.
pub tracked struct VdcState {
    ghost closed: bool,
    /// Objects whose final cell take capability has been claimed, possibly before publication.
    ghost claimed_terminal_objects: ISet<ObjId>,
    /// Expected version after all registered accesses to each object.
    ghost registered: IMap<ObjId, SeqNum>,
    /// Tasks and access sets in registration order, used by the sequential reference execution.
    ghost log: Seq<Transaction>,
    /// Tasks whose successful completion evidence has been recorded.
    ghost completed: ISet<TaskId>,
    ghost allocated_task_ids: ISet<TaskId>,
    /// Setup authority for each object; registration and collection must use these exact authorities.
    ghost auth_ids: IMap<ObjId, AuthorityId>,
    tracked initial_permits: IMap<ObjId, Permit>,
    /// Instance id of each created cell, keyed by its slot.
    ghost cells: IMap<ObjKey, InstanceId>,
    /// Publication receipts of joined tasks, keyed by successor slot.
    tracked receipts: IMap<ObjKey, Receipt>,
}

/// The version of `obj` after the first `p` logged tasks.
pub open spec fn version_after(log: Seq<Transaction>, p: int, obj: ObjId) -> SeqNum {
    SeqNum { value: (INITIAL_VERSION + access_count(log.take(p), obj)) as u64 }
}

/// A logged task's successor identities are the recorded cells of its successor slots.
/// It depends only on the log and the cells, so operations that keep both keep it.
pub open spec fn outputs_registered(
    log: Seq<Transaction>,
    cells: IMap<ObjKey, InstanceId>,
    task_id: TaskId,
    outputs: IMap<ObjKey, InstanceId>,
) -> bool {
    &&& log_task_ids(log).contains(task_id)
    &&& outputs.submap_of(cells)
    &&& forall|p: int, slot: ObjKey|
        #![trigger log[p], outputs.contains_key(slot)]
        0 <= p < log.len() && log[p].task_id == task_id ==> (outputs.contains_key(slot)
            <==> log[p].access_set.contains(slot.0) && slot.1 == version_after(log, p + 1, slot.0))
}

impl VdcState {
    pub(super) proof fn empty() -> (tracked state: Self)
        ensures
            state.wf(),
            !state.is_closed(),
            state.claimed_terminal_objects() == ISet::<ObjId>::empty(),
            state.registered() == IMap::<ObjId, SeqNum>::empty(),
            state.log() == Seq::<Transaction>::empty(),
            state.completed() == ISet::<TaskId>::empty(),
            state.allocated_task_ids() == ISet::<TaskId>::empty(),
            state.auth_ids() == IMap::<ObjId, AuthorityId>::empty(),
            state.cells() == IMap::<ObjKey, InstanceId>::empty(),
    {
        broadcast use {vstd::imap::group_imap_lemmas, vstd::iset::group_iset_lemmas};

        let tracked state = Self {
            closed: false,
            claimed_terminal_objects: ISet::empty(),
            registered: IMap::empty(),
            log: Seq::empty(),
            completed: ISet::empty(),
            allocated_task_ids: ISet::empty(),
            auth_ids: IMap::empty(),
            initial_permits: IMap::tracked_empty(),
            cells: IMap::empty(),
            receipts: IMap::tracked_empty(),
        };
        assert(state.initial_permits.dom() =~= state.auth_ids().dom().difference(
            state.registered().dom(),
        ));
        assert(state.initial_permissions_wf());
        assert(log_well_formed(state.log()));
        state
    }

    pub(super) proof fn record_allocation(tracked &mut self, id: TaskId)
        requires
            old(self).wf(),
        ensures
            self.wf(),
            self.is_closed() == old(self).is_closed(),
            self.registered() == old(self).registered(),
            self.log() == old(self).log(),
            self.completed() == old(self).completed(),
            self.auth_ids() == old(self).auth_ids(),
            self.claimed_terminal_objects() == old(self).claimed_terminal_objects(),
            self.allocated_task_ids() == old(self).allocated_task_ids().insert(id),
            self.cells() == old(self).cells(),
    {
        self.allocated_task_ids = self.allocated_task_ids.insert(id);
    }

    pub(super) proof fn claim_terminal(tracked &mut self, obj: ObjId)
        requires
            old(self).wf(),
            old(self).is_closed(),
        ensures
            self.wf(),
            self.is_closed(),
            self.registered() == old(self).registered(),
            self.log() == old(self).log(),
            self.allocated_task_ids() == old(self).allocated_task_ids(),
            self.completed() == old(self).completed(),
            self.auth_ids() == old(self).auth_ids(),
            self.claimed_terminal_objects() == old(self).claimed_terminal_objects().insert(obj),
            self.cells() == old(self).cells(),
            self.receipt_slots() == old(self).receipt_slots(),
    {
        self.claimed_terminal_objects = self.claimed_terminal_objects.insert(obj);
    }

    /// Initial permissions remain with the coordinator until their first registration.
    pub closed spec fn initial_permissions_wf(self) -> bool {
        &&& self.registered().dom().subset_of(self.auth_ids().dom())
        &&& self.initial_permits.dom() == self.auth_ids().dom().difference(self.registered().dom())
        &&& forall|obj: ObjId| #[trigger]
            self.initial_permits.contains_key(obj) ==> self.initial_permits[obj].wf()
                && self.initial_permits[obj].obj == obj && self.initial_permits[obj].version().value
                == INITIAL_VERSION && self.initial_permits[obj].auth_id == self.auth_ids()[obj]
    }

    /// The next registered access consumes the reference prefix's version.
    pub(crate) proof fn lemma_registered_input_version(self, obj: ObjId)
        requires
            self.wf(),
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
    /// Its receipts become the coordinator's evidence that each successor cell was published.
    /// Requiring input receipts here covers drivers that join without `join_with_state`.
    pub(crate) proof fn record_completion(
        tracked &mut self,
        tracked done: crate::verified_rt::task::TaskCompletion,
    )
        requires
            old(self).wf(),
            old(self).registered_outputs(done.task_id(), done.outputs()),
            old(self).inputs_published(done.task_id()),
        ensures
            self.wf(),
            self.is_closed() == old(self).is_closed(),
            self.claimed_terminal_objects() == old(self).claimed_terminal_objects(),
            self.registered() == old(self).registered(),
            self.log() == old(self).log(),
            self.allocated_task_ids() == old(self).allocated_task_ids(),
            self.auth_ids() == old(self).auth_ids(),
            self.completed() == old(self).completed().insert(done.task_id()),
            self.cells() == old(self).cells(),
    {
        self.completed = self.completed.insert(done.task_id());
        self.receipts.tracked_union_prefer_right(done.into_receipts());
    }

    /// The task's successor identities are the cells recorded for its successor slots.
    pub open spec fn registered_outputs(
        self,
        task_id: TaskId,
        outputs: IMap<ObjKey, InstanceId>,
    ) -> bool {
        outputs_registered(self.log(), self.cells(), task_id, outputs)
    }

    /// Every task whose outputs were registered in `prev` keeps them registered.
    pub open spec fn keeps_outputs(self, prev: VdcState) -> bool {
        forall|t: TaskId, outputs: IMap<ObjKey, InstanceId>|
            #![trigger outputs_registered(self.log(), self.cells(), t, outputs)]
            prev.registered_outputs(t, outputs) ==> self.registered_outputs(t, outputs)
    }

    /// Each of the task's inputs above the initial version has a recorded receipt.
    pub open spec fn inputs_published(self, task_id: TaskId) -> bool {
        forall|p: int, obj: ObjId|
            0 <= p < self.log().len() && self.log()[p].task_id == task_id
                && #[trigger] self.log()[p].access_set.contains(obj) && access_count(
                self.log().take(p),
                obj,
            ) > 0 ==> self.receipt_slots().contains((obj, version_after(self.log(), p, obj)))
    }

    /// Registration lemma: once the first `p` tasks complete, every version they produced has a receipt.
    pub proof fn lemma_prefix_published(self, p: int)
        requires
            self.wf(),
            0 <= p <= self.log().len(),
            forall|q: int|
                0 <= q < p ==> self.completed().contains(#[trigger] self.log()[q].task_id),
        ensures
            p < self.log().len() ==> self.inputs_published(self.log()[p].task_id),
            p == self.log().len() ==> forall|obj: ObjId| #[trigger]
                self.registered().contains_key(obj) ==> self.receipt_slots().contains(
                    (obj, self.registered()[obj]),
                ),
    {
        let log = self.log;
        // The last accessor before `p` completed, and its successor slot is the version at `p`.
        assert forall|obj: ObjId| #[trigger]
            access_count(log.take(p), obj) > 0 implies self.receipts.contains_key(
            (obj, version_after(log, p, obj)),
        ) by {
            let prefix = log.take(p);
            lemma_last_accessor(prefix, obj);
            let q = last_accessor(prefix, obj)->Some_0;
            assert(prefix.take(q) =~= log.take(q));
            assert(log.take(q + 1).drop_last() =~= log.take(q));
        }
        // After the whole log, that version is the registered one.
        if p == log.len() {
            assert(log.take(p) =~= log);
        }
    }

    /// Borrow the receipt recorded for a published slot.
    pub(crate) proof fn tracked_receipt(tracked &self, slot: ObjKey) -> (tracked receipt: &Receipt)
        requires
            self.wf(),
            self.receipt_slots().contains(slot),
        ensures
            self.cells().contains_key(slot),
            receipt.inst_id() == self.cells()[slot],
    {
        self.receipts.tracked_borrow(slot)
    }

    pub closed spec fn cells(self) -> IMap<ObjKey, InstanceId> {
        self.cells
    }

    pub closed spec fn receipt_slots(self) -> ISet<ObjKey> {
        self.receipts.dom()
    }

    /// No recorded cell is above its object's registered version, receipts match the recorded cells,
    /// and each completed task's successor slots have receipts.
    pub closed spec fn receipts_wf(self) -> bool {
        &&& forall|slot: ObjKey| #[trigger]
            self.cells.contains_key(slot) ==> self.registered.contains_key(slot.0) && slot.1.value
                <= self.registered[slot.0].value
        &&& forall|slot: ObjKey| #[trigger]
            self.receipts.contains_key(slot) ==> self.cells.contains_key(slot)
                && self.receipts[slot].inst_id() == self.cells[slot]
        &&& forall|p: int, obj: ObjId|
            0 <= p < self.log.len() && self.completed.contains(self.log[p].task_id)
                && #[trigger] self.log[p].access_set.contains(obj) ==> self.receipts.contains_key(
                (obj, version_after(self.log, p + 1, obj)),
            )
    }

    /// Tasks and their access sets, in registration order.
    pub closed spec fn log(self) -> Seq<Transaction> {
        self.log
    }

    /// Each object advances one version per logged access, and task IDs cannot repeat.
    pub open spec fn wf(self) -> bool {
        &&& self.initial_permissions_wf()
        &&& self.receipts_wf()
        &&& (!self.is_closed() ==> self.claimed_terminal_objects() == ISet::<ObjId>::empty())
        &&& self.completed().subset_of(log_task_ids(self.log()))
        &&& log_well_formed(self.log())
        &&& log_task_ids(self.log()).subset_of(self.allocated_task_ids())
        &&& forall|obj: ObjId|
            #![trigger access_count(self.log(), obj)]
            #![trigger self.registered().contains_key(obj)]
            INITIAL_VERSION + access_count(self.log(), obj) <= MAX_VERSION && (
            self.registered().contains_key(obj) <==> access_count(self.log(), obj) > 0) && (
            self.registered().contains_key(obj) ==> self.registered()[obj].value == INITIAL_VERSION
                + access_count(self.log(), obj))
    }

    pub closed spec fn is_closed(self) -> bool {
        self.closed
    }

    pub closed spec fn claimed_terminal_objects(self) -> ISet<ObjId> {
        self.claimed_terminal_objects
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

impl Vdc {
    /// Keep initial permissions in erased coordinator state for direct first-access transfer.
    pub fn register_initial_permissions(
        &self,
        init_objs: &Vec<ObjId>,
        Tracked(initial_permits): Tracked<IMap<ObjId, Permit>>,
        Tracked(state): Tracked<&mut VdcState>,
    )
        requires
            self.cells_match(*old(state)),
            old(state).wf(),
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
            self.cells_match(*state),
            state.wf(),
            !state.is_closed(),
            state.registered() == old(state).registered(),
            state.log() == old(state).log(),
            state.allocated_task_ids() == old(state).allocated_task_ids(),
            state.completed() == old(state).completed(),
            state.cells() == old(state).cells(),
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
        proof {
            broadcast use vstd::imap::group_imap_lemmas;
            broadcast use vstd::iset::group_iset_lemmas;

            let ghost objects = ISet::new(
                |obj: ObjId|
                    exists|i: int| 0 <= i < init_objs@.len() && #[trigger] init_objs@[i] == obj,
            );
            assert(objects.subset_of(initial_permits.dom()));
            let tracked mut available = initial_permits;
            let tracked initial = available.tracked_remove_keys(objects);
            let ghost ids = IMap::new(
                |obj: ObjId| objects.contains(obj),
                |obj: ObjId| initial[obj].auth_id,
            );
            state.auth_ids = state.auth_ids.union_prefer_right(ids);
            state.initial_permits.tracked_union_prefer_right(initial);
            assert(state.initial_permits.dom() =~= state.auth_ids().dom().difference(
                state.registered().dom(),
            ));
            assert(state.initial_permissions_wf());
        }
    }

    /// Register the task, record its access set, and return the cells its worker uses.
    pub(crate) fn register_task_bundle_with_state(
        &mut self,
        task: VTaskId,
        task_spec: &TaskSpec,
        Ghost(auth_ids): Ghost<IMap<ObjId, AuthorityId>>,
        Tracked(state): Tracked<&mut VdcState>,
    ) -> (result: VerifiedRtExecHandleBundle)
        requires
            old(self).cells_match(*old(state)),
            old(state).wf(),
            !old(state).is_closed(),
            old(state).allocated_task_ids().contains(task.id()),
            !log_task_ids(old(state).log()).contains(task.id()),
            obj_versions_match_registered_view(old(state).registered(), task_spec.view()),
            forall|obj: ObjId|
                #![auto]
                obj_versions_access_set(task_spec.view()).contains(obj) ==> auth_ids.contains_key(
                    obj,
                ),
            // Use the setup authorities so the returned cells match this run's initial permissions.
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
            self.cells_match(*state),
            self.next_id() == old(self).next_id(),
            state.wf(),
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
            forall|i: int|
                #![trigger result.prior_cells[i]]
                0 <= i < result.prior_cells.len() ==> (result.prior_cells[i] is Initial
                    <==> task_spec.view()[i].1.value == INITIAL_VERSION),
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
                0 <= i < result.prior_cells.len() ==> result.prior_cells[i].accepts_input(
                    result.prior_take_caps@[i],
                    result.initial_permits@,
                ),
            forall|i: int|
                #![auto]
                0 <= i < result.next_cells.len() ==> result.next_publish_caps@[i].instance_id()
                    == result.next_cells[i].inst_id(),
            state.registered_outputs(task.id(), cell_ids(result.next_cells@)),
            state.keeps_outputs(*old(state)),
            // Each predecessor is the recorded cell for its slot, so its producer's receipt covers it.
            forall|i: int|
                #![trigger result.prior_cells[i]]
                0 <= i < result.prior_cells.len() && result.prior_cells[i] is Predecessor
                    ==> state.cells().contains_key(result.prior_cells[i].slot())
                    && result.prior_cells[i]->Predecessor_0.inst_id()
                    == state.cells()[result.prior_cells[i].slot()],
    {
        proof {
            use_type_invariant(task_spec);
            lemma_next_slot_seq_len(task_spec.view());
        }
        let ghost task_id = task.id();
        let ghost old_state = *state;
        let ghost old_log = state.log();
        let ghost old_registered = state.registered();
        let ghost access = obj_versions_access_set(task_spec.view());
        let VerifiedRtExecHandleBundle {
            prior_cells,
            next_cells,
            prior_take_caps: Tracked(prior_take_caps),
            initial_permits: _,
            next_publish_caps: Tracked(next_publish_caps),
        } = self.claim_task_cells(task_spec, Tracked(&*state));
        proof {
            assert forall|i: int|
                #![trigger prior_cells[i]]
                #![trigger next_cells[i]]
                0 <= i < prior_cells.len() implies {
                &&& prior_cells[i].slot().1 == sequential_execution(old_log).get_version(
                    prior_cells[i].slot().0,
                )
                &&& prior_cells[i].auth_id() == auth_ids[prior_slot_seq(task_spec.view())[i].0]
                &&& next_cells[i].slot() == next_slot_seq(task_spec.view())[i]
                &&& next_cells[i].auth_id() == auth_ids[next_slot_seq(task_spec.view())[i].0]
            } by {
                lemma_prior_slot_seq_entry(task_spec.view(), i);
                lemma_prior_slot_seq_entry_obj(task_spec.view(), i);
                lemma_next_slot_seq_entry(task_spec.view(), i);
                lemma_registered_match_entry_at_or_after_initial(
                    old_registered,
                    task_spec.view(),
                    i,
                );
                state.lemma_registered_input_version(prior_cells[i].slot().0);
            }
        }
        let tracked initial_permits;
        proof {
            broadcast use vstd::imap::group_imap_lemmas;

            let ghost keys = state.initial_permits.dom().intersect(access);
            initial_permits = state.initial_permits.tracked_remove_keys(keys);
            assert forall|i: int|
                #![trigger prior_cells[i]]
                0 <= i < prior_cells.len() implies prior_cells[i].accepts_input(
                prior_take_caps[i],
                initial_permits,
            ) by {
                lemma_prior_slot_seq_entry_obj(task_spec.view(), i);
                lemma_registered_match_entry_at_or_after_initial(
                    old_registered,
                    task_spec.view(),
                    i,
                );
                if prior_cells[i] is Initial {
                    let obj = prior_cells[i].slot().0;
                    assert(!old_registered.contains_key(obj));
                    assert(keys.contains(obj));
                    assert(initial_permits.contains_key(obj));
                }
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
            state.cells = state.cells.union_prefer_right(cell_ids(next_cells@));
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
        proof {
            assert(state.initial_permits.dom() =~= state.auth_ids().dom().difference(
                state.registered().dom(),
            ));
            assert(state.initial_permissions_wf());
            Vdc::lemma_record_cells(old_state, *state, task_id, task_spec.view(), next_cells@);
        }
        VerifiedRtExecHandleBundle {
            prior_cells,
            next_cells,
            prior_take_caps: Tracked(prior_take_caps),
            initial_permits: Tracked(initial_permits),
            next_publish_caps: Tracked(next_publish_caps),
        }
    }

    /// Registration records each successor cell and keeps earlier tasks' outputs registered.
    proof fn lemma_record_cells(
        old_state: VdcState,
        new_state: VdcState,
        task_id: TaskId,
        view: Seq<(ObjId, SeqNum)>,
        next_cells: Seq<Arc<AuthorityCell>>,
    )
        requires
            old_state.wf(),
            task_spec_well_formed(view),
            obj_versions_match_registered_view(old_state.registered(), view),
            new_state.log == old_state.log.push(
                Transaction { task_id, access_set: obj_versions_access_set(view) },
            ),
            new_state.registered == registered_view_after_verified_rt_registration_fn(
                old_state.registered,
                view,
            ),
            new_state.cells == old_state.cells.union_prefer_right(cell_ids(next_cells)),
            new_state.receipts == old_state.receipts,
            new_state.completed == old_state.completed,
            log_well_formed(new_state.log),
            next_cells.len() == view.len(),
            forall|i: int|
                0 <= i < view.len() ==> #[trigger] next_cells[i].slot() == (
                    view[i].0,
                    view[i].1.next_spec(),
                ),
        ensures
            new_state.receipts_wf(),
            new_state.registered_outputs(task_id, cell_ids(next_cells)),
            new_state.keeps_outputs(old_state),
    {
        let old_log = old_state.log;
        let new_log = new_state.log;
        let n = old_log.len() as int;
        let access = obj_versions_access_set(view);
        // The new task is last, and its id is fresh.
        assert(new_log[n].task_id == task_id);
        assert(!log_task_ids(old_log).contains(task_id)) by {
            if log_task_ids(old_log).contains(task_id) {
                let q = choose|q: int| 0 <= q < n && #[trigger] old_log[q].task_id == task_id;
                assert(new_log[q].task_id == new_log[n].task_id);
            }
        }
        // Each new slot is its object's next version, beyond every recorded cell.
        assert forall|slot: ObjKey| #[trigger]
            cell_ids(next_cells).contains_key(slot) implies access.contains(slot.0)
            && new_state.registered.contains_key(slot.0) && slot.1 == new_state.registered[slot.0]
            && slot.1.value == INITIAL_VERSION + access_count(new_log, slot.0)
            && !old_state.cells.contains_key(slot) by {
            let i = choose|i: int|
                0 <= i < next_cells.len() && #[trigger] next_cells[i].slot() == slot;
            lemma_registered_match_entry_at_or_after_initial(old_state.registered, view, i);
            assert(access_count(new_log, slot.0) == access_count(old_log, slot.0) + 1) by {
                assert(new_log.drop_last() == old_log);
            }
        }
        // Earlier prefixes of the log are unchanged.
        assert forall|p: int, obj: ObjId| 0 <= p < n implies #[trigger] version_after(
            new_log,
            p + 1,
            obj,
        ) == version_after(old_log, p + 1, obj) by {
            assert(new_log.take(p + 1) =~= old_log.take(p + 1));
        }
        // Outputs of the new task.
        assert forall|p: int, slot: ObjKey|
            #![trigger new_log[p], cell_ids(next_cells).contains_key(slot)]
            0 <= p < new_log.len() && new_log[p].task_id == task_id implies (cell_ids(
            next_cells,
        ).contains_key(slot) <==> new_log[p].access_set.contains(slot.0) && slot.1 == version_after(
            new_log,
            p + 1,
            slot.0,
        )) by {
            assert(new_log.take(n + 1) =~= new_log);
            if new_log[p].access_set.contains(slot.0) && slot.1 == version_after(
                new_log,
                p + 1,
                slot.0,
            ) {
                let i = choose|i: int| 0 <= i < view.len() && #[trigger] view[i].0 == slot.0;
                lemma_registered_match_entry_at_or_after_initial(old_state.registered, view, i);
                assert(access_count(new_log, slot.0) == access_count(old_log, slot.0) + 1) by {
                    assert(new_log.drop_last() == old_log);
                }
                assert(next_cells[i].slot() == slot);
            }
        }
        // Earlier tasks precede the new entry, so their outputs stay registered.
        assert forall|t: TaskId, outputs: IMap<ObjKey, InstanceId>| #[trigger]
            old_state.registered_outputs(t, outputs) implies new_state.registered_outputs(
            t,
            outputs,
        ) by {
            let q = choose|q: int| 0 <= q < n && #[trigger] old_log[q].task_id == t;
            assert(new_log[q].task_id == t);
            assert forall|slot: ObjKey| #[trigger]
                outputs.contains_key(slot) implies new_state.cells.contains_key(slot)
                && new_state.cells[slot] == outputs[slot] by {
                assert(!cell_ids(next_cells).contains_key(slot));
            }
            assert forall|p: int, slot: ObjKey|
                #![trigger new_log[p], outputs.contains_key(slot)]
                0 <= p < new_log.len() && new_log[p].task_id == t implies (outputs.contains_key(
                slot,
            ) <==> new_log[p].access_set.contains(slot.0) && slot.1 == version_after(
                new_log,
                p + 1,
                slot.0,
            )) by {
                assert(new_log[p] == old_log[p]);
            }
        }
    }

    /// End registration permanently before extracting any terminal capability.
    /// This does not wait for workers; terminal collection later needs each final receipt.
    pub proof fn close(&self, tracked state: &mut VdcState)
        requires
            old(state).wf(),
            !old(state).is_closed(),
        ensures
            state.wf(),
            state.is_closed(),
            state.registered() == old(state).registered(),
            state.log() == old(state).log(),
            state.allocated_task_ids() == old(state).allocated_task_ids(),
            state.completed() == old(state).completed(),
            state.auth_ids() == old(state).auth_ids(),
            state.claimed_terminal_objects() == ISet::<ObjId>::empty(),
            state.cells() == old(state).cells(),
    {
        state.closed = true;
    }
}

} // verus!
