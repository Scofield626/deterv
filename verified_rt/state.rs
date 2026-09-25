// Copyright (c) Mysten Labs, Inc.
// SPDX-License-Identifier: Apache-2.0
#![deny(unsafe_code)]
use std::sync::Arc;

use super::vdc::{TrustedVdc, TrustedVdcState};
use crate::framework::boundary::head_version;
use crate::framework::concurrent_ghost::{init_obj_invariant, AccessPermit, ObjInvariant};
use crate::framework::refinement::{
    abstraction, head_matches_access_counts, lemma_runtime_refines_sequential,
};
use crate::framework::sequential_model::{
    access_count, lemma_sequential_execution_well_formed, log_task_ids, log_well_formed,
    sequential_execution, ExecutionState, Transaction,
};
use crate::framework::types::*;
use vstd::map::{group_map_axioms, Map};
use vstd::prelude::*;
use vstd::seq::Seq;
use vstd::set::{group_set_axioms, Set};

verus! {

/// Per-object concurrent commit state paired with the verified runtime.
///
/// Head advancement happens on the *worker* side via per-object access permit
/// commits (`commit_one`), not on the coordinator side.  The coordinator
/// only needs the VDC registration state and the per-object invariants.
///
/// `invariants` are shared and never consumed.  Initial-version access permits
/// are pre-published into `AuthorityCell`s at init time rather than held in a
/// pool here; all acquisition paths go through `wait_and_take`.
pub struct ConcurrentRtState {
    pub invariants: Tracked<Map<ObjId, Arc<ObjInvariant>>>,
    /// Terminal batons: the dispatcher's held per-object `AccessPermit`s,
    /// harvested at quiescence.  Empty until the post-`join` acquisition step
    /// populates it; the abstract head is a pure read-out of these.
    pub terminal_permits: Tracked<Map<ObjId, AccessPermit>>,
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

    /// The abstract head, read out of the held terminal batons.  Pure
    /// projection — no `agree`, no invariant-open needed to *define* it.
    pub open spec fn head(self) -> Map<ObjId, SeqNum> {
        Map::new(
            |obj: ObjId| self.terminal_permits@.contains_key(obj),
            |obj: ObjId| self.terminal_permits@[obj].version(),
        )
    }
}

impl TrustedVdcState {
    pub open spec fn final_state(self, concurrent: ConcurrentRtState) -> ExecutionState {
        abstraction(DepState { head: concurrent.head(), completed_tasks: self.completed() })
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
        theorem_runtime_refines_sequential(concurrent, self.completed(), self.log());
    }
}

/// The concurrent runtime's harvested state refines `sequential_execution(log)`.
///
/// The abstract head is now a **projection of held ghost** — `conc_state.head()`,
/// read out of the terminal `AccessPermit`s the dispatcher provably *holds* — not a
/// free `Map` handed in as an assumption. A `AccessPermit` is a `tracked` resource
/// that cannot be fabricated, so taking `conc_state` by `tracked &` anchors the
/// conclusion to ghost the running system actually owns. The proof body is the
/// same algebra as before, now over the held map; it calls down into
/// `lemma_runtime_refines_sequential` (framework layer) for the per-object bridge.
///
/// Two premises carry the parts the runtime cannot prove itself:
///   - each held terminal permit's version equals `INITIAL + access_count(log, obj)`
///     — the runtime↔log correspondence. The runtime materializes no
///     `Seq<Transaction>` log, so this has no carrier and is a premise, not an
///     `assume`/`external_body`. The projection covers the
///     `head == permit.version()` half; this premise is the
///     `permit.version() == INITIAL + access_count` half.
///   - every accessed object has a terminal permit (the dispatcher retains one
///     terminal slot per accessed object).
pub proof fn theorem_runtime_refines_sequential(
    tracked conc_state: &ConcurrentRtState,
    completed_tasks: Set<TaskId>,
    log: Seq<Transaction>,
)
    requires
        conc_state.wf(),
        log_well_formed(log),
        completed_tasks == log_task_ids(log),
        sequential_execution(log).well_formed(),
        abstraction(DepState { head: conc_state.head(), completed_tasks }).well_formed(),
        forall|obj: ObjId| #![auto] INITIAL_VERSION + access_count(log, obj) <= MAX_VERSION,
        // residual runtime↔log premise (no carrier in runtime; NOT an assume):
        forall|obj: ObjId|
            #![auto]
            conc_state.terminal_permits@.contains_key(obj)
                ==> conc_state.terminal_permits@[obj].version().value == INITIAL_VERSION
                + access_count(log, obj),
        // coverage: every accessed object has a terminal permit:
        forall|obj: ObjId|
            #![auto]
            access_count(log, obj) > 0 ==> conc_state.terminal_permits@.contains_key(obj),
    ensures
        abstraction(DepState { head: conc_state.head(), completed_tasks }) == sequential_execution(
            log,
        ),
{
    broadcast use group_map_axioms;

    let dep = DepState { head: conc_state.head(), completed_tasks };
    assert(head_matches_access_counts(dep, log)) by {
        assert forall|obj: ObjId|
            #![auto]
            INITIAL_VERSION + access_count(log, obj) <= MAX_VERSION implies head_version(
            dep.head,
            obj,
        ).value == INITIAL_VERSION + access_count(log, obj) by {
            if conc_state.terminal_permits@.contains_key(obj) {
                assert(dep.head.contains_key(obj));
                assert(dep.head[obj] == conc_state.terminal_permits@[obj].version());
            } else {
                // coverage contrapositive: no permit ==> access_count == 0
                assert(access_count(log, obj) == 0);
                assert(!dep.head.contains_key(obj));
            }
        }
    }
    lemma_runtime_refines_sequential(dep, log);
}

proof fn lemma_insert_preserves_wf(
    rest_invariants: Map<ObjId, Arc<ObjInvariant>>,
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
    broadcast use group_map_axioms;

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

proof fn init_concurrent_state_rec(init_head: Map<ObjId, SeqNum>) -> (tracked result: (
    ConcurrentRtState,
    Map<ObjId, AccessPermit>,
))
    requires
        init_head.dom().finite(),
        forall|obj: ObjId|
            #![auto]
            init_head.contains_key(obj) ==> init_head[obj].value == INITIAL_VERSION,
    ensures
        result.0.wf(),
        result.0.terminal_permits@ == Map::<ObjId, AccessPermit>::empty(),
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
        let tracked access_permits = Map::<ObjId, AccessPermit>::tracked_empty();
        let tracked invariants = Map::<ObjId, Arc<ObjInvariant>>::tracked_empty();
        let tracked terminal_permits = Map::<ObjId, AccessPermit>::tracked_empty();
        let tracked state = ConcurrentRtState {
            invariants: Tracked(invariants),
            terminal_permits: Tracked(terminal_permits),
        };
        broadcast use group_map_axioms;

        (state, access_permits)
    } else {
        broadcast use group_map_axioms;
        broadcast use group_set_axioms;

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
        let tracked terminal_permits = Map::<ObjId, AccessPermit>::tracked_empty();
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

impl TrustedVdc {
    /// Build the concurrent companion state and initial access permits.
    ///
    /// Returns `(ConcurrentRtState, Map<ObjId, AccessPermit>)`.  The caller must
    /// pass the permits to `TrustedVdc::pre_publish_initial_cells` so they are
    /// deposited into the pre-published `(obj, INITIAL_VERSION)` cells; thereafter
    /// all acquisition paths go through `wait_and_take`.
    pub proof fn init_concurrent_state(&self, init_head: Map<ObjId, SeqNum>) -> (tracked result: (
        ConcurrentRtState,
        Map<ObjId, AccessPermit>,
    ))
        requires
            init_head.dom().finite(),
            forall|obj: ObjId|
                #![auto]
                init_head.contains_key(obj) ==> init_head[obj].value == INITIAL_VERSION,
        ensures
            result.0.wf(),
            result.0.terminal_permits@ == Map::<ObjId, AccessPermit>::empty(),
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
