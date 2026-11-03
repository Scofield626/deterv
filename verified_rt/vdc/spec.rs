//! Specifications for task input, dependency slots, and the registered version view,
//! plus `VdcState`, the registration history, and the proof steps that change it.
use std::sync::Arc;

use super::proof::lemma_registered_match_entry_at_or_after_initial;
use crate::framework::permissions::Permit;
use crate::framework::proof::sequential::lemma_last_accessor;
use crate::framework::spec::sequential::{
    access_count, last_accessor, log_task_ids, log_well_formed, Transaction,
};
use crate::framework::types::*;
use crate::verified_rt::authority_cell::{cell_ids, AuthorityCell, Receipt};
use vstd::imap::IMap;
use vstd::iset::ISet;
use vstd::prelude::*;
use vstd::seq::Seq;

verus! {

pub open spec fn task_spec_well_formed(obj_versions: Seq<(ObjId, SeqNum)>) -> bool {
    &&& unique_obj_ids(obj_versions)
    &&& forall|i: int| #![auto] 0 <= i < obj_versions.len() ==> obj_versions[i].1.can_advance()
}

/// Internal uniqueness predicate for normalized task input.
pub open spec fn unique_obj_ids(obj_versions: Seq<(ObjId, SeqNum)>) -> bool {
    forall|i: int, j: int|
        #![auto]
        0 <= i < j < obj_versions.len() ==> obj_versions[i].0.id != obj_versions[j].0.id
}

/// The set of objects mentioned by one verified-runtime `obj_versions` list.
///
/// This intentionally collapses duplicate `(obj, seq)` entries to a pure object
/// set, matching the access-set view used by the ghost `register_task` model.
pub open spec fn obj_versions_access_set(obj_versions: Seq<(ObjId, SeqNum)>) -> ISet<ObjId> {
    ISet::new(
        |obj: ObjId|
            exists|i: int| 0 <= i < obj_versions.len() && #[trigger] obj_versions[i].0 == obj,
    )
}

/// The sequence number associated with `obj` in `obj_versions`.
///
/// With `TaskSpec` normalization, each object appears at most once, so
/// "first occurrence" is the only occurrence.
pub open spec fn first_seq_for_obj(obj_versions: Seq<(ObjId, SeqNum)>, obj: ObjId) -> SeqNum
    recommends
        obj_versions_access_set(obj_versions).contains(obj),
{
    let i = choose|i: int|
        0 <= i < obj_versions.len() && #[trigger] obj_versions[i].0 == obj && forall|j: int|
            #![auto]
            0 <= j < i ==> obj_versions[j].0 != obj;
    obj_versions[i].1
}

/// The defaulting registered-version view used by `Vdc`.
pub open spec fn registered_version_from_view(
    registered: IMap<ObjId, SeqNum>,
    obj: ObjId,
) -> SeqNum {
    if registered.contains_key(obj) {
        registered[obj]
    } else {
        SeqNum { value: INITIAL_VERSION }
    }
}

/// Runtime version-consistency phrased directly over a `Vdc` registered view.
pub open spec fn obj_versions_match_registered_view(
    registered: IMap<ObjId, SeqNum>,
    obj_versions: Seq<(ObjId, SeqNum)>,
) -> bool {
    forall|obj: ObjId|
        #![auto]
        obj_versions_access_set(obj_versions).contains(obj) ==> first_occurrence_map(
            obj_versions,
        )[obj] == registered_version_from_view(registered, obj)
}

/// Ghost post-state of the registered view after one verified-runtime registration.
pub open spec fn registered_view_after_verified_rt_registration(
    old_registered: IMap<ObjId, SeqNum>,
    new_registered: IMap<ObjId, SeqNum>,
    obj_versions: Seq<(ObjId, SeqNum)>,
) -> bool
    recommends
        forall|obj: ObjId|
            #![auto]
            obj_versions_access_set(obj_versions).contains(obj) ==> registered_version_from_view(
                old_registered,
                obj,
            ).value < MAX_VERSION,
{
    &&& new_registered.dom() == old_registered.dom().union(obj_versions_access_set(obj_versions))
    &&& forall|obj: ObjId|
        #![auto]
        obj_versions_access_set(obj_versions).contains(obj) ==> new_registered.contains_key(obj)
            && new_registered[obj] == registered_version_from_view(old_registered, obj).next_spec()
    &&& forall|obj: ObjId|
        #![auto]
        !obj_versions_access_set(obj_versions).contains(obj) && old_registered.contains_key(obj)
            ==> new_registered.contains_key(obj) && new_registered[obj] == old_registered[obj]
}

/// The exact registered-view map after one verified-runtime registration.
pub open spec fn registered_view_after_verified_rt_registration_fn(
    old_registered: IMap<ObjId, SeqNum>,
    obj_versions: Seq<(ObjId, SeqNum)>,
) -> IMap<ObjId, SeqNum> {
    IMap::new(
        |obj: ObjId|
            old_registered.contains_key(obj) || obj_versions_access_set(obj_versions).contains(obj),
        |obj: ObjId|
            if obj_versions_access_set(obj_versions).contains(obj) {
                registered_version_from_view(old_registered, obj).next_spec()
            } else {
                old_registered[obj]
            },
    )
}

/// The per-object first-occurrence map induced by verified-runtime dedup.
pub open spec fn first_occurrence_map(obj_versions: Seq<(ObjId, SeqNum)>) -> IMap<ObjId, SeqNum> {
    IMap::new(
        |obj: ObjId| obj_versions_access_set(obj_versions).contains(obj),
        |obj: ObjId| first_seq_for_obj(obj_versions, obj),
    )
}

/// Each task slot has one permission source: its initial permission or a predecessor cell.
pub(crate) open spec fn prior_slot_seq(obj_versions: Seq<(ObjId, SeqNum)>) -> Seq<(ObjId, SeqNum)> {
    obj_versions
}

/// The concrete successor-slot sequence for `obj_versions`.
pub(crate) open spec fn next_slot_seq(obj_versions: Seq<(ObjId, SeqNum)>) -> Seq<(ObjId, SeqNum)>
    decreases obj_versions.len(),
{
    if obj_versions.len() == 0 {
        Seq::empty()
    } else {
        let prefix = obj_versions.take(obj_versions.len() - 1);
        let last = obj_versions[obj_versions.len() - 1];
        next_slot_seq(prefix).push((last.0, last.1.next_spec()))
    }
}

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

/// A cell produced by the task at `q` has level `q`.
/// Each input of the task at `p` comes from its producer `q < p`, the last earlier accessor, at the version it reads.
pub proof fn lemma_producer_level(log: Seq<Transaction>, p: int, obj: ObjId) -> (q: int)
    requires
        0 <= p <= log.len(),
        access_count(log.take(p), obj) > 0,
    ensures
        0 <= q < p,
        log[q].access_set.contains(obj),
        version_after(log, q + 1, obj) == version_after(log, p, obj),
{
    let q = last_accessor(log.take(p), obj)->Some_0;
    lemma_last_accessor(log.take(p), obj);
    assert(log.take(p).take(q) =~= log.take(q));
    assert(log.take(q + 1).drop_last() =~= log.take(q));
    q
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

    /// Record genesis authorities and keep their permits until each object's first registration.
    pub(super) proof fn record_initial_permits(
        tracked &mut self,
        tracked initial: IMap<ObjId, Permit>,
    )
        requires
            old(self).wf(),
            !old(self).is_closed(),
            forall|obj: ObjId| #[trigger]
                initial.contains_key(obj) ==> !old(self).auth_ids().contains_key(obj)
                    && initial[obj].obj == obj && initial[obj].version().value == INITIAL_VERSION
                    && initial[obj].wf(),
        ensures
            self.wf(),
            !self.is_closed(),
            self.claimed_terminal_objects() == old(self).claimed_terminal_objects(),
            self.registered() == old(self).registered(),
            self.log() == old(self).log(),
            self.allocated_task_ids() == old(self).allocated_task_ids(),
            self.completed() == old(self).completed(),
            self.cells() == old(self).cells(),
            self.receipt_slots() == old(self).receipt_slots(),
            self.auth_ids() == old(self).auth_ids().union_prefer_right(
                IMap::new(
                    |obj: ObjId| initial.contains_key(obj),
                    |obj: ObjId| initial[obj].auth_id,
                ),
            ),
    {
        broadcast use vstd::imap::group_imap_lemmas;
        broadcast use vstd::iset::group_iset_lemmas;

        let ghost ids = IMap::new(
            |obj: ObjId| initial.contains_key(obj),
            |obj: ObjId| initial[obj].auth_id,
        );
        self.auth_ids = self.auth_ids.union_prefer_right(ids);
        self.initial_permits.tracked_union_prefer_right(initial);
        assert(self.initial_permits.dom() =~= self.auth_ids().dom().difference(
            self.registered().dom(),
        ));
        assert(self.initial_permissions_wf());
    }

    /// Append one task to the log, advance its objects, record its successor cells,
    /// and release the initial permits of objects it registers first.
    pub(super) proof fn record_registration(
        tracked &mut self,
        task_id: TaskId,
        obj_versions: Seq<(ObjId, SeqNum)>,
        next_cells: Seq<Arc<AuthorityCell>>,
    ) -> (tracked initial: IMap<ObjId, Permit>)
        requires
            old(self).wf(),
            !old(self).is_closed(),
            old(self).allocated_task_ids().contains(task_id),
            !log_task_ids(old(self).log()).contains(task_id),
            task_spec_well_formed(obj_versions),
            obj_versions_match_registered_view(old(self).registered(), obj_versions),
            forall|obj: ObjId| #[trigger]
                obj_versions_access_set(obj_versions).contains(obj) ==> old(
                    self,
                ).auth_ids().contains_key(obj),
            forall|obj: ObjId|
                #![auto]
                obj_versions_access_set(obj_versions).contains(obj) && old(
                    self,
                ).registered().contains_key(obj) ==> old(self).registered()[obj].value
                    < MAX_VERSION,
            next_cells.len() == obj_versions.len(),
            forall|i: int|
                0 <= i < obj_versions.len() ==> #[trigger] next_cells[i].slot() == (
                    obj_versions[i].0,
                    obj_versions[i].1.next_spec(),
                ),
        ensures
            self.wf(),
            !self.is_closed(),
            self.claimed_terminal_objects() == old(self).claimed_terminal_objects(),
            self.allocated_task_ids() == old(self).allocated_task_ids(),
            self.completed() == old(self).completed(),
            self.auth_ids() == old(self).auth_ids(),
            self.receipt_slots() == old(self).receipt_slots(),
            self.log() == old(self).log().push(
                Transaction { task_id, access_set: obj_versions_access_set(obj_versions) },
            ),
            self.registered() == registered_view_after_verified_rt_registration_fn(
                old(self).registered(),
                obj_versions,
            ),
            self.cells() == old(self).cells().union_prefer_right(cell_ids(next_cells)),
            self.registered_outputs(task_id, cell_ids(next_cells)),
            self.keeps_outputs(*old(self)),
            forall|obj: ObjId| #[trigger]
                initial.contains_key(obj) <==> obj_versions_access_set(obj_versions).contains(obj)
                    && !old(self).registered().contains_key(obj),
            forall|obj: ObjId| #[trigger]
                initial.contains_key(obj) ==> initial[obj].wf() && initial[obj].obj == obj
                    && initial[obj].version().value == INITIAL_VERSION && initial[obj].auth_id
                    == old(self).auth_ids()[obj],
    {
        broadcast use vstd::imap::group_imap_lemmas;

        let ghost old_state = *self;
        let ghost old_log = self.log;
        let ghost old_registered = self.registered;
        let ghost access = obj_versions_access_set(obj_versions);
        let ghost keys = self.initial_permits.dom().intersect(access);
        let tracked initial = self.initial_permits.tracked_remove_keys(keys);
        // Record the task and advance the versions of every object in its access set.
        self.registered = registered_view_after_verified_rt_registration_fn(
            old_registered,
            obj_versions,
        );
        let txn = Transaction { task_id, access_set: access };
        self.log = old_log.push(txn);
        self.cells = self.cells.union_prefer_right(cell_ids(next_cells));
        assert(self.registered().dom() =~= old_registered.dom().union(access));
        assert(self.log().drop_last() == old_log);
        assert(self.log().last() == txn);
        // Add this task ID without changing the earlier entries.
        assert(log_task_ids(self.log()) =~= log_task_ids(old_log).insert(task_id)) by {
            assert forall|tid: TaskId| #[trigger]
                log_task_ids(self.log()).contains(tid) <==> log_task_ids(old_log).contains(tid)
                    || tid == task_id by {
                if log_task_ids(self.log()).contains(tid) {
                    let i = choose|i: int|
                        0 <= i < self.log().len() && #[trigger] self.log()[i].task_id == tid;
                    if i < old_log.len() {
                        assert(old_log[i].task_id == tid);
                    }
                } else if log_task_ids(old_log).contains(tid) {
                    let i = choose|i: int|
                        0 <= i < old_log.len() && #[trigger] old_log[i].task_id == tid;
                    assert(self.log()[i].task_id == tid);
                } else if tid == task_id {
                    assert(self.log()[old_log.len() as int].task_id == tid);
                }
            }
        }
        // This task's ID is absent from earlier log entries.
        assert(log_well_formed(self.log())) by {
            assert forall|i: int, j: int|
                #![auto]
                0 <= i < j < self.log().len() implies self.log()[i].task_id
                != self.log()[j].task_id by {
                if j == old_log.len() {
                    assert(log_task_ids(old_log).contains(old_log[i].task_id));
                }
            }
        }
        // Each declared object gains one version, including read-only accesses.
        assert forall|obj: ObjId|
            #![trigger access_count(self.log(), obj)]
            INITIAL_VERSION + access_count(self.log(), obj) <= MAX_VERSION && (
            self.registered().contains_key(obj) <==> access_count(self.log(), obj) > 0) && (
            self.registered().contains_key(obj) ==> self.registered()[obj].value == INITIAL_VERSION
                + access_count(self.log(), obj)) by {
            assert(access_count(self.log(), obj) == access_count(old_log, obj) + if access.contains(
                obj,
            ) {
                1nat
            } else {
                0nat
            });
        }
        assert(self.initial_permits.dom() =~= self.auth_ids().dom().difference(
            self.registered().dom(),
        ));
        assert(self.initial_permissions_wf());
        VdcState::lemma_record_cells(old_state, *self, task_id, obj_versions, next_cells);
        initial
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
            !log_task_ids(old_state.log).contains(task_id),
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
        // The new task is last in the log.
        assert(new_log[n].task_id == task_id);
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
        }
    }

    /// End registration permanently; terminal claims may follow.
    pub(super) proof fn close(tracked &mut self)
        requires
            old(self).wf(),
            !old(self).is_closed(),
        ensures
            self.wf(),
            self.is_closed(),
            self.registered() == old(self).registered(),
            self.log() == old(self).log(),
            self.allocated_task_ids() == old(self).allocated_task_ids(),
            self.completed() == old(self).completed(),
            self.auth_ids() == old(self).auth_ids(),
            self.claimed_terminal_objects() == ISet::<ObjId>::empty(),
            self.cells() == old(self).cells(),
            self.receipt_slots() == old(self).receipt_slots(),
    {
        self.closed = true;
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

    pub closed spec fn completed(self) -> ISet<TaskId> {
        self.completed
    }

    /// Consume evidence produced after the worker applies effects and publishes.
    /// Its receipts become the coordinator's evidence that each successor cell was published.
    /// Requiring input receipts here also orders completions that callers record without `join_with_state`.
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
        &&& log_task_ids(self.log()).contains(task_id)
        &&& outputs.submap_of(self.cells())
        &&& forall|p: int, slot: ObjKey|
            #![trigger self.log()[p], outputs.contains_key(slot)]
            0 <= p < self.log().len() && self.log()[p].task_id == task_id ==> (outputs.contains_key(
                slot,
            ) <==> self.log()[p].access_set.contains(slot.0) && slot.1 == version_after(
                self.log(),
                p + 1,
                slot.0,
            ))
    }

    /// Every task whose outputs were registered in `prev` keeps them registered.
    pub open spec fn keeps_outputs(self, prev: VdcState) -> bool {
        forall|t: TaskId, outputs: IMap<ObjKey, InstanceId>|
            #![trigger self.registered_outputs(t, outputs)]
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
        // Each input's producer lies below `p`, so it completed and published that version.
        assert forall|obj: ObjId| #[trigger]
            access_count(log.take(p), obj) > 0 implies self.receipts.contains_key(
            (obj, version_after(log, p, obj)),
        ) by {
            lemma_producer_level(log, p, obj);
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

} // verus!
