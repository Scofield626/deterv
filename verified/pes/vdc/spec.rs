//! Specifications for task input and the registered version view,
//! plus `VdcState`, the registration history, and the proof steps that change it.
use std::sync::Arc;

use super::proof::{lemma_producer, lemma_registered_entry};
use crate::framework::permissions::Permit;
use crate::framework::spec::sequential::{
    access_count, last_accessor, log_has_unique_task_ids, log_task_ids, Transaction,
};
use crate::framework::store::objs_of;
use crate::framework::types::*;
use crate::verified::pes::authority_cell::{cell_ids, AuthorityCell, Receipt};
use vstd::imap::IMap;
use vstd::iset::ISet;
use vstd::prelude::*;
use vstd::seq::Seq;

verus! {

/// Each object appears once, and each version can advance.
pub open spec fn task_spec_well_formed(obj_versions: Seq<(ObjId, SeqNum)>) -> bool {
    &&& forall|i: int, j: int|
        #![auto]
        0 <= i < j < obj_versions.len() ==> obj_versions[i].0.id != obj_versions[j].0.id
    &&& forall|i: int| #![auto] 0 <= i < obj_versions.len() ==> obj_versions[i].1.can_advance()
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
        objs_of(obj_versions).contains(obj) ==> declared_versions(obj_versions)[obj]
            == registered_version_from_view(registered, obj)
}

/// The registered view after one registration: each declared object advances one version.
pub open spec fn registered_after(
    old_registered: IMap<ObjId, SeqNum>,
    obj_versions: Seq<(ObjId, SeqNum)>,
) -> IMap<ObjId, SeqNum> {
    IMap::new(
        |obj: ObjId| old_registered.contains_key(obj) || objs_of(obj_versions).contains(obj),
        |obj: ObjId|
            if objs_of(obj_versions).contains(obj) {
                registered_version_from_view(old_registered, obj).next_spec()
            } else {
                old_registered[obj]
            },
    )
}

/// The version declared for each object; `TaskSpec` declares each object once.
pub open spec fn declared_versions(obj_versions: Seq<(ObjId, SeqNum)>) -> IMap<ObjId, SeqNum> {
    IMap::new(
        |obj: ObjId| objs_of(obj_versions).contains(obj),
        |obj: ObjId|
            obj_versions[choose|i: int|
                0 <= i < obj_versions.len() && #[trigger] obj_versions[i].0 == obj].1,
    )
}

/// The ghost fields of `VdcState`. Transitions state their effect as a struct update.
pub ghost struct VdcView {
    pub closed: bool,
    /// Expected version after all registered accesses to each object.
    pub registered: IMap<ObjId, SeqNum>,
    /// Tasks and access sets in registration order.
    pub log: Seq<Transaction>,
    /// Tasks whose successful completion evidence has been recorded.
    pub completed: ISet<TaskId>,
    pub allocated_task_ids: ISet<TaskId>,
    /// Setup authority for each object; registration must use these exact authorities.
    pub auth_ids: IMap<ObjId, AuthorityId>,
    /// Instance id of each created cell, keyed by its slot.
    pub cells: IMap<ObjKey, InstanceId>,
}

/// Exclusively owned registration history and lifecycle state for one `Vdc`.
/// Registration, completion, and final refinement reasoning over this state are verified.
pub tracked struct VdcState {
    ghost view: VdcView,
    tracked initial_permits: IMap<ObjId, Permit>,
    /// Publication receipts of joined tasks, keyed by successor slot.
    tracked receipts: IMap<ObjKey, Receipt>,
}

/// The version of `obj` after the first `p` logged tasks.
pub open spec fn version_after(log: Seq<Transaction>, p: int, obj: ObjId) -> SeqNum {
    SeqNum { value: (INITIAL_VERSION + access_count(log.take(p), obj)) as u64 }
}

/// The versions of the objects that the task at `p` accesses, before it runs.
pub open spec fn input_versions(log: Seq<Transaction>, p: int) -> IMap<ObjId, SeqNum> {
    IMap::new(|obj: ObjId| log[p].access_set.contains(obj), |obj: ObjId| version_after(log, p, obj))
}

/// Worker `p` awaits worker `q` if `q` is the last task before `p` to access an object of `p`.
pub open spec fn awaits(log: Seq<Transaction>, p: int, q: int) -> bool {
    exists|obj: ObjId|
        #[trigger] log[p].access_set.contains(obj) && last_accessor(log.take(p), obj) == Some(q)
}

impl VdcState {
    pub(super) proof fn empty() -> (tracked state: Self)
        ensures
            state.wf(),
            !state.is_closed(),
            state.registered() == IMap::<ObjId, SeqNum>::empty(),
            state.log() == Seq::<Transaction>::empty(),
            state.completed() == ISet::<TaskId>::empty(),
            state.allocated_task_ids() == ISet::<TaskId>::empty(),
            state.auth_ids() == IMap::<ObjId, AuthorityId>::empty(),
    {
        let tracked state = Self {
            view: VdcView {
                closed: false,
                registered: IMap::empty(),
                log: Seq::empty(),
                completed: ISet::empty(),
                allocated_task_ids: ISet::empty(),
                auth_ids: IMap::empty(),
                cells: IMap::empty(),
            },
            initial_permits: IMap::tracked_empty(),
            receipts: IMap::tracked_empty(),
        };
        assert(state.initial_permits.dom() =~= state.auth_ids().dom().difference(
            state.registered().dom(),
        ));
        state
    }

    pub(super) proof fn record_allocation(tracked &mut self, id: TaskId)
        requires
            old(self).wf(),
        ensures
            self.wf(),
            self@ == (VdcView {
                allocated_task_ids: old(self)@.allocated_task_ids.insert(id),
                ..old(self)@
            }),
    {
        self.view.allocated_task_ids = self.view.allocated_task_ids.insert(id);
    }

    /// Record genesis authorities and keep their permits until each object's first registration.
    pub(crate) proof fn record_initial_permits(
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
            self@ == (VdcView {
                auth_ids: old(self)@.auth_ids.union_prefer_right(
                    IMap::new(
                        |obj: ObjId| initial.contains_key(obj),
                        |obj: ObjId| initial[obj].auth_id,
                    ),
                ),
                ..old(self)@
            }),
    {
        let ghost ids = IMap::new(
            |obj: ObjId| initial.contains_key(obj),
            |obj: ObjId| initial[obj].auth_id,
        );
        self.view.auth_ids = self.view.auth_ids.union_prefer_right(ids);
        self.initial_permits.tracked_union_prefer_right(initial);
        assert(self.initial_permits.dom() =~= self.auth_ids().dom().difference(
            self.registered().dom(),
        ));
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
            spawn_requires(*old(self), task_id, obj_versions),
            task_spec_well_formed(obj_versions),
            next_cells.len() == obj_versions.len(),
            forall|i: int|
                0 <= i < obj_versions.len() ==> #[trigger] next_cells[i].slot() == (
                    obj_versions[i].0,
                    obj_versions[i].1.next_spec(),
                ),
        ensures
            self.wf(),
            self@ == (VdcView {
                log: old(self)@.log.push(
                    Transaction { task_id, access_set: objs_of(obj_versions) },
                ),
                registered: registered_after(old(self)@.registered, obj_versions),
                cells: old(self)@.cells.union_prefer_right(cell_ids(next_cells)),
                ..old(self)@
            }),
            self.registered_outputs(task_id, cell_ids(next_cells)),
            self.keeps_outputs(*old(self)),
            forall|obj: ObjId| #[trigger]
                initial.contains_key(obj) <==> objs_of(obj_versions).contains(obj)
                    && !old(self).registered().contains_key(obj),
            forall|obj: ObjId| #[trigger]
                initial.contains_key(obj) ==> initial[obj].wf() && initial[obj].obj == obj
                    && initial[obj].version().value == INITIAL_VERSION && initial[obj].auth_id
                    == old(self).auth_ids()[obj],
    {
        broadcast use vstd::imap::group_imap_lemmas;

        let ghost old_state = *self;
        let ghost old_log = self.view.log;
        let ghost old_registered = self.view.registered;
        let ghost access = objs_of(obj_versions);
        let ghost keys = self.initial_permits.dom().intersect(access);
        let tracked initial = self.initial_permits.tracked_remove_keys(keys);
        // Record the task and advance the versions of every object in its access set.
        self.view.registered = registered_after(old_registered, obj_versions);
        let txn = Transaction { task_id, access_set: access };
        self.view.log = old_log.push(txn);
        self.view.cells = self.view.cells.union_prefer_right(cell_ids(next_cells));
        assert(self.log().drop_last() == old_log);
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
        let new_log = self.log();
        let n = old_log.len() as int;
        // The new task is last in the log.
        assert(new_log[n].task_id == task_id);
        // Each new slot is its object's next version, beyond every recorded cell.
        assert forall|slot: ObjKey| #[trigger]
            cell_ids(next_cells).contains_key(slot) implies access.contains(slot.0)
            && self.registered().contains_key(slot.0) && slot.1 == self.registered()[slot.0]
            && slot.1.value == INITIAL_VERSION + access_count(new_log, slot.0)
            && !old_state.cells().contains_key(slot) by {
            let i = choose|i: int|
                0 <= i < next_cells.len() && #[trigger] next_cells[i].slot() == slot;
            lemma_registered_entry(old_state.registered(), obj_versions, i);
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
                let i = choose|i: int|
                    0 <= i < obj_versions.len() && #[trigger] obj_versions[i].0 == slot.0;
                lemma_registered_entry(old_state.registered(), obj_versions, i);
                assert(access_count(new_log, slot.0) == access_count(old_log, slot.0) + 1) by {
                    assert(new_log.drop_last() == old_log);
                }
                assert(next_cells[i].slot() == slot);
            }
        }
        // Earlier tasks precede the new entry, so their outputs stay registered.
        assert forall|t: TaskId, outputs: IMap<ObjKey, InstanceId>| #[trigger]
            old_state.registered_outputs(t, outputs) implies self.registered_outputs(
            t,
            outputs,
        ) by {
            let q = choose|q: int| 0 <= q < n && #[trigger] old_log[q].task_id == t;
            assert(new_log[q].task_id == t);
        }
        initial
    }

    /// End registration permanently.
    pub(crate) proof fn close(tracked &mut self)
        requires
            old(self).wf(),
            !old(self).is_closed(),
        ensures
            self.wf(),
            self@ == (VdcView { closed: true, ..old(self)@ }),
    {
        self.view.closed = true;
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

    pub open spec fn completed(self) -> ISet<TaskId> {
        self@.completed
    }

    /// Consume evidence produced after the worker applies effects and publishes.
    /// Its receipts become the coordinator's evidence that each successor cell was published.
    /// Requiring input receipts here also orders completions recorded without `join_with_state`.
    pub(crate) proof fn record_completion(
        tracked &mut self,
        tracked done: crate::verified::pes::task::TaskCompletion,
    )
        requires
            old(self).wf(),
            old(self).registered_outputs(done.task_id(), done.outputs()),
            old(self).inputs_published(done.task_id()),
        ensures
            self.wf(),
            self@ == (VdcView {
                completed: old(self)@.completed.insert(done.task_id()),
                ..old(self)@
            }),
    {
        self.view.completed = self.view.completed.insert(done.task_id());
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

    /// Once the tasks that the task at `p` awaits complete, each of its inputs has a receipt.
    pub proof fn lemma_inputs_published(self, p: int)
        requires
            self.wf(),
            0 <= p < self.log().len(),
            forall|q: int|
                awaits(self.log(), p, q) ==> self.completed().contains(
                    #[trigger] self.log()[q].task_id,
                ),
        ensures
            self.inputs_published(self.log()[p].task_id),
    {
        let log = self.log();
        // Each input's producer is the last earlier accessor of its object, which `p` awaits.
        assert forall|obj: ObjId|
            #[trigger] log[p].access_set.contains(obj) && access_count(log.take(p), obj)
                > 0 implies self.receipts.contains_key((obj, version_after(log, p, obj))) by {
            lemma_producer(log, p, obj);
        }
    }

    pub open spec fn cells(self) -> IMap<ObjKey, InstanceId> {
        self@.cells
    }

    pub closed spec fn receipt_slots(self) -> ISet<ObjKey> {
        self.receipts.dom()
    }

    /// No recorded cell is above its object's registered version, receipts match the recorded cells,
    /// and each completed task's successor slots have receipts.
    pub closed spec fn receipts_wf(self) -> bool {
        let v = self.view;
        &&& forall|slot: ObjKey| #[trigger]
            v.cells.contains_key(slot) ==> v.registered.contains_key(slot.0) && slot.1.value
                <= v.registered[slot.0].value
        &&& forall|slot: ObjKey| #[trigger]
            self.receipts.contains_key(slot) ==> v.cells.contains_key(slot)
                && self.receipts[slot].inst_id() == v.cells[slot]
        &&& forall|p: int, obj: ObjId|
            0 <= p < v.log.len() && v.completed.contains(v.log[p].task_id)
                && #[trigger] v.log[p].access_set.contains(obj) ==> self.receipts.contains_key(
                (obj, version_after(v.log, p + 1, obj)),
            )
    }

    /// Tasks and their access sets, in registration order.
    pub open spec fn log(self) -> Seq<Transaction> {
        self@.log
    }

    /// Each object advances one version per logged access, and task IDs cannot repeat.
    pub open spec fn wf(self) -> bool {
        &&& self.initial_permissions_wf()
        &&& self.receipts_wf()
        &&& self.completed().subset_of(log_task_ids(self.log()))
        &&& log_has_unique_task_ids(self.log())
        &&& log_task_ids(self.log()).subset_of(self.allocated_task_ids())
        &&& forall|obj: ObjId|
            #![trigger access_count(self.log(), obj)]
            #![trigger self.registered().contains_key(obj)]
            INITIAL_VERSION + access_count(self.log(), obj) <= MAX_VERSION && (
            self.registered().contains_key(obj) <==> access_count(self.log(), obj) > 0) && (
            self.registered().contains_key(obj) ==> self.registered()[obj].value == INITIAL_VERSION
                + access_count(self.log(), obj))
    }

    pub closed spec fn view(self) -> VdcView {
        self.view
    }

    pub open spec fn is_closed(self) -> bool {
        self@.closed
    }

    pub open spec fn registered(self) -> IMap<ObjId, SeqNum> {
        self@.registered
    }

    pub open spec fn allocated_task_ids(self) -> ISet<TaskId> {
        self@.allocated_task_ids
    }

    pub open spec fn auth_ids(self) -> IMap<ObjId, AuthorityId> {
        self@.auth_ids
    }
}

/// The spawn precondition shared by all spawn functions, apart from the runtime's `wf`.
pub open spec fn spawn_requires(
    st: VdcState,
    task_id: TaskId,
    obj_versions: Seq<(ObjId, SeqNum)>,
) -> bool {
    &&& !st.is_closed()
    &&& st.allocated_task_ids().contains(task_id)
    &&& !log_task_ids(st.log()).contains(task_id)
    &&& obj_versions_match_registered_view(st.registered(), obj_versions)
    &&& forall|obj: ObjId|
        #![auto]
        objs_of(obj_versions).contains(obj) && st.registered().contains_key(obj)
            ==> st.registered()[obj].value < MAX_VERSION
    // Each accessed object has a setup authority.
    &&& forall|obj: ObjId|
        #![auto]
        objs_of(obj_versions).contains(obj) ==> st.auth_ids().contains_key(obj)
}

/// The controller state after registering one task: it is logged and its objects advance.
/// Its cells may change, but every earlier task keeps its registered outputs.
pub open spec fn registered_task(
    old_st: VdcState,
    st: VdcState,
    task_id: TaskId,
    obj_versions: Seq<(ObjId, SeqNum)>,
) -> bool {
    &&& st.wf()
    &&& st@ == (VdcView {
        log: old_st@.log.push(Transaction { task_id, access_set: objs_of(obj_versions) }),
        registered: registered_after(old_st@.registered, obj_versions),
        cells: st@.cells,
        ..old_st@
    })
    &&& st.keeps_outputs(old_st)
}

} // verus!
