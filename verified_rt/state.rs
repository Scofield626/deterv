#![deny(unsafe_code)]
use std::sync::Arc;

use super::vdc::{Vdc, VdcState};
use crate::framework::gsm;
use crate::framework::permissions::{init_obj_invariant, AccessPermit, ObjInvariant};
use crate::framework::refinement::{head_matches_access_counts, lemma_runtime_refines_sequential};
use crate::framework::spec::sequential::{
    access_count, lemma_sequential_execution_well_formed, log_task_ids, log_well_formed,
    sequential_execution, ExecutionState, Transaction,
};
use crate::framework::spec::versions::head_version;
use crate::framework::types::*;
use vstd::imap::{group_imap_lemmas, IMap};
use vstd::iset::{group_iset_lemmas, ISet};
use vstd::prelude::*;
use vstd::seq::Seq;

verus! {

/// Per-object concurrent commit state paired with the verified runtime.
///
/// Head advancement happens on the *worker* side via per-object access permit
/// commits (`commit_one`), not on the coordinator side.  The coordinator
/// only needs the VDC registration state and the per-object invariants.
///
/// `invariants` are shared and never consumed.  Initial-version access permits
/// stay in the coordinator's `VdcState` until first registration.
/// Later accessors acquire permissions from predecessor cells.
pub struct ConcurrentRtState {
    pub invariants: Tracked<IMap<ObjId, Arc<ObjInvariant>>>,
    /// Terminal batons: the dispatcher's held per-object `AccessPermit`s,
    /// harvested at quiescence.  Empty until the post-`join` acquisition step
    /// populates it; the final head is a pure read-out of these.
    pub terminal_permits: Tracked<IMap<ObjId, AccessPermit>>,
}

impl ConcurrentRtState {
    pub open spec fn wf(self) -> bool {
        &&& (forall|obj: ObjId|
            #![auto]
            self.invariants@.contains_key(obj) ==> self.invariants@[obj].constant().0 == obj)
        &&& (forall|obj: ObjId|
            #![auto]
            self.terminal_permits@.contains_key(obj) ==> {
                &&& self.terminal_permits@[obj].wf()
                &&& self.terminal_permits@[obj].obj == obj
                &&& self.invariants@.contains_key(obj)
                &&& self.terminal_permits@[obj].auth_id == self.invariants@[obj].constant().1
            })
    }

    /// The harvested head, read out of the held terminal batons.  Pure
    /// projection — no `agree`, no invariant-open needed to *define* it.
    pub open spec fn head(self) -> IMap<ObjId, SeqNum> {
        IMap::new(
            |obj: ObjId| self.terminal_permits@.contains_key(obj),
            |obj: ObjId| self.terminal_permits@[obj].version(),
        )
    }

    /// Restrict the object protocol states to the held terminal permits.
    /// This is a final snapshot, not the global state while workers execute.
    pub open spec fn terminal_objects(self) -> IMap<ObjId, gsm::ObjectVersion::State> {
        IMap::new(
            |obj: ObjId| self.terminal_permits@.contains_key(obj),
            |obj: ObjId| self.terminal_permits@[obj].state(),
        )
    }
}

impl VdcState {
    pub open spec fn final_state(self, concurrent: ConcurrentRtState) -> ExecutionState {
        ExecutionState { object_versions: concurrent.head(), executed_tasks: self.completed() }
    }

    /// Local ownership facts established by terminal harvest; no reference-log premise.
    pub open spec fn terminal_matches(self, concurrent: ConcurrentRtState) -> bool {
        &&& concurrent.wf()
        &&& concurrent.terminal_permits@.dom() == self.harvested()
        &&& forall|obj: ObjId| #[trigger]
            concurrent.terminal_permits@.contains_key(obj) ==> self.registered().contains_key(obj)
                && self.auth_ids().contains_key(obj) && concurrent.terminal_permits@[obj].auth_id
                == self.auth_ids()[obj] && concurrent.terminal_permits@[obj].version()
                == self.registered()[obj]
    }

    /// Counts follow from registration history; completion requires successful joins.
    pub proof fn finish(tracked &self, tracked concurrent: &ConcurrentRtState)
        requires
            self.history_wf(),
            self.is_closed(),
            self.completed() == log_task_ids(self.log()),
            self.harvested() == self.registered().dom(),
            self.terminal_matches(*concurrent),
        ensures
            self.final_state(*concurrent) == sequential_execution(self.log()),
            gsm::well_formed(concurrent.terminal_objects()),
            gsm::head(concurrent.terminal_objects()) == sequential_execution(
                self.log(),
            ).object_versions,
    {
        lemma_sequential_execution_well_formed(self.log());
        assert(self.final_state(*concurrent).well_formed()) by {
            assert forall|obj: ObjId| #[trigger]
                concurrent.head().contains_key(obj) implies concurrent.head()[obj].value
                > INITIAL_VERSION by {
                assert(self.registered().contains_key(obj));
                assert(access_count(self.log(), obj) > 0);
            }
        }
        lemma_harvested_refines_sequential(concurrent, self.completed(), self.log());
        assert(gsm::head(concurrent.terminal_objects()) =~= concurrent.head());
    }
}

/// Algebraic bridge used by `VdcState::finish` after its owned history,
/// successful joins, and harvest have established these premises.
/// This helper is not a standalone runtime-to-log theorem.
pub(crate) proof fn lemma_harvested_refines_sequential(
    tracked conc_state: &ConcurrentRtState,
    completed_tasks: ISet<TaskId>,
    log: Seq<Transaction>,
)
    requires
        conc_state.wf(),
        log_well_formed(log),
        completed_tasks == log_task_ids(log),
        sequential_execution(log).well_formed(),
        (ExecutionState {
            object_versions: conc_state.head(),
            executed_tasks: completed_tasks,
        }).well_formed(),
        forall|obj: ObjId| #![auto] INITIAL_VERSION + access_count(log, obj) <= MAX_VERSION,
        // Established by the controller history and terminal harvest:
        forall|obj: ObjId|
            #![auto]
            conc_state.terminal_permits@.contains_key(obj)
                ==> conc_state.terminal_permits@[obj].version().value == INITIAL_VERSION
                + access_count(log, obj),
        // Coverage of every accessed object:
        forall|obj: ObjId|
            #![auto]
            access_count(log, obj) > 0 ==> conc_state.terminal_permits@.contains_key(obj),
    ensures
        (ExecutionState { object_versions: conc_state.head(), executed_tasks: completed_tasks })
            == sequential_execution(log),
{
    broadcast use group_imap_lemmas;

    let final_state = ExecutionState {
        object_versions: conc_state.head(),
        executed_tasks: completed_tasks,
    };
    assert(head_matches_access_counts(final_state, log)) by {
        assert forall|obj: ObjId|
            #![auto]
            INITIAL_VERSION + access_count(log, obj) <= MAX_VERSION implies head_version(
            final_state.object_versions,
            obj,
        ).value == INITIAL_VERSION + access_count(log, obj) by {
            if conc_state.terminal_permits@.contains_key(obj) {
                assert(final_state.object_versions.contains_key(obj));
                assert(final_state.object_versions[obj]
                    == conc_state.terminal_permits@[obj].version());
            } else {
                // coverage contrapositive: no permit ==> access_count == 0
                assert(access_count(log, obj) == 0);
                assert(!final_state.object_versions.contains_key(obj));
            }
        }
    }
    lemma_runtime_refines_sequential(final_state, log);
}

proof fn lemma_insert_preserves_wf(
    rest_invariants: IMap<ObjId, Arc<ObjInvariant>>,
    obj: ObjId,
    inv: Arc<ObjInvariant>,
)
    requires
        forall|inv_obj: ObjId|
            #![auto]
            rest_invariants.contains_key(inv_obj) ==> rest_invariants[inv_obj].constant().0
                == inv_obj,
        !rest_invariants.contains_key(obj),
        inv.constant().0 == obj,
    ensures
        forall|inv_obj: ObjId|
            #![auto]
            rest_invariants.insert(obj, inv).contains_key(inv_obj) ==> rest_invariants.insert(
                obj,
                inv,
            )[inv_obj].constant().0 == inv_obj,
{
    broadcast use group_imap_lemmas;

    assert forall|inv_obj: ObjId|
        #![auto]
        rest_invariants.insert(obj, inv).contains_key(inv_obj) implies rest_invariants.insert(
        obj,
        inv,
    )[inv_obj].constant().0 == inv_obj by {
        if inv_obj != obj {
            assert(rest_invariants.contains_key(inv_obj));
        }
    }
}

proof fn init_concurrent_state_rec(init_head: IMap<ObjId, SeqNum>) -> (tracked result: (
    ConcurrentRtState,
    IMap<ObjId, AccessPermit>,
))
    requires
        init_head.dom().finite(),
        forall|obj: ObjId|
            #![auto]
            init_head.contains_key(obj) ==> init_head[obj].value == INITIAL_VERSION,
    ensures
        result.0.wf(),
        result.0.terminal_permits@ == IMap::<ObjId, AccessPermit>::empty(),
        result.0.invariants@.dom() == init_head.dom(),
        result.1.dom() == init_head.dom(),
        forall|obj: ObjId|
            #![auto]
            init_head.contains_key(obj) ==> result.0.invariants@.contains_key(obj)
                && result.1.contains_key(obj) && result.0.invariants@[obj].constant().0 == obj
                && result.0.invariants@[obj].constant().1 == result.1[obj].auth_id
                && result.1[obj].obj == obj && result.1[obj].version() == init_head[obj]
                && result.1[obj].wf(),
    decreases init_head.len(),
{
    if init_head.len() == 0 {
        let tracked access_permits = IMap::<ObjId, AccessPermit>::tracked_empty();
        let tracked invariants = IMap::<ObjId, Arc<ObjInvariant>>::tracked_empty();
        let tracked terminal_permits = IMap::<ObjId, AccessPermit>::tracked_empty();
        let tracked state = ConcurrentRtState {
            invariants: Tracked(invariants),
            terminal_permits: Tracked(terminal_permits),
        };
        broadcast use group_imap_lemmas;

        (state, access_permits)
    } else {
        broadcast use group_imap_lemmas;
        broadcast use group_iset_lemmas;

        let obj = init_head.dom().choose();
        let version = init_head[obj];
        let rest = init_head.remove(obj);
        init_head.lemma_remove_key_len(obj);
        let tracked (mut sub_state, mut sub_permits) = init_concurrent_state_rec(rest);
        let tracked mut invariants = sub_state.invariants.get();
        let ghost rest_invariants = invariants;
        let tracked (inv, ghost_var) = init_obj_invariant(obj, version, obj.id as int);
        let tracked inv = Arc::new(inv);
        let tracked inv_for_map = inv.clone();
        invariants.tracked_insert(obj, inv_for_map);
        sub_permits.tracked_insert(obj, ghost_var);
        let tracked terminal_permits = IMap::<ObjId, AccessPermit>::tracked_empty();
        let tracked state = ConcurrentRtState {
            invariants: Tracked(invariants),
            terminal_permits: Tracked(terminal_permits),
        };
        assert(!rest_invariants.contains_key(obj));
        lemma_insert_preserves_wf(rest_invariants, obj, inv);
        assert(state.wf());
        assert forall|head_obj: ObjId|
            #![auto]
            init_head.contains_key(head_obj) implies state.invariants@.contains_key(head_obj)
            && sub_permits.contains_key(head_obj) && state.invariants@[head_obj].constant().0
            == head_obj && state.invariants@[head_obj].constant().1 == sub_permits[head_obj].auth_id
            && sub_permits[head_obj].obj == head_obj && sub_permits[head_obj].version()
            == init_head[head_obj] && sub_permits[head_obj].wf() by {
            if head_obj != obj {
                assert(rest.contains_key(head_obj));
                assert(rest[head_obj] == init_head[head_obj]);
            }
        }
        (state, sub_permits)
    }
}

impl Vdc {
    /// Build the concurrent companion state and initial access permits.
    ///
    /// Returns `(ConcurrentRtState, IMap<ObjId, AccessPermit>)`.  The caller must
    /// pass the permits to `Vdc::register_initial_permissions` so they are
    /// retained in tracked coordinator state until each object's first registration.
    /// Later accessors acquire permissions through predecessor notifications.
    pub proof fn init_concurrent_state(&self, init_head: IMap<ObjId, SeqNum>) -> (tracked result: (
        ConcurrentRtState,
        IMap<ObjId, AccessPermit>,
    ))
        requires
            init_head.dom().finite(),
            forall|obj: ObjId|
                #![auto]
                init_head.contains_key(obj) ==> init_head[obj].value == INITIAL_VERSION,
        ensures
            result.0.wf(),
            result.0.terminal_permits@ == IMap::<ObjId, AccessPermit>::empty(),
            result.0.invariants@.dom() == init_head.dom(),
            result.1.dom() == init_head.dom(),
            forall|obj: ObjId|
                #![auto]
                init_head.contains_key(obj) ==> result.0.invariants@.contains_key(obj)
                    && result.1.contains_key(obj) && result.0.invariants@[obj].constant().0 == obj
                    && result.0.invariants@[obj].constant().1 == result.1[obj].auth_id
                    && result.1[obj].obj == obj && result.1[obj].version() == init_head[obj]
                    && result.1[obj].wf(),
    {
        init_concurrent_state_rec(init_head)
    }
}

} // verus!
