#![deny(unsafe_code)]
use std::sync::Arc;

use super::vdc::VdcState;
use crate::framework::gsm;
use crate::framework::permissions::{init_obj_invariant, ObjInvariant, Permit};
use crate::framework::refinement::{head_matches_access_counts, lemma_runtime_refines_sequential};
use crate::framework::spec::sequential::{
    access_count, lemma_sequential_execution_well_formed, log_task_ids, log_well_formed,
    sequential_execution, ExecutionState, Transaction,
};
use crate::framework::spec::versions::head_version;
use crate::framework::store::{authority_store, StoreGenesis};
use crate::framework::types::*;
use vstd::imap::{group_imap_lemmas, IMap};
use vstd::iset::{group_iset_lemmas, ISet};
use vstd::prelude::*;
use vstd::seq::Seq;

verus! {

/// Shared authority handles selected during task registration.
/// Each authority chain owns its object in one store.
pub tracked struct Authorities {
    pub tracked handles: IMap<ObjId, Arc<ObjInvariant>>,
    pub ghost store_id: int,
}

impl Authorities {
    pub open spec fn wf(self) -> bool {
        forall|obj: ObjId| #[trigger]
            self.handles.contains_key(obj) ==> self.handles[obj].constant().0 == obj
                && authority_store(self.handles[obj].constant().1) == self.store_id
    }
}

/// Owned permits collected from the final publication for each accessed object.
pub tracked struct TerminalPermits {
    pub tracked permits: IMap<ObjId, Permit>,
}

impl TerminalPermits {
    pub proof fn empty() -> (tracked result: Self)
        ensures
            result.wf(),
            result.permits == IMap::<ObjId, Permit>::empty(),
    {
        Self { permits: IMap::tracked_empty() }
    }

    pub open spec fn wf(self) -> bool {
        forall|obj: ObjId| #[trigger]
            self.permits.contains_key(obj) ==> self.permits[obj].wf() && self.permits[obj].obj
                == obj
    }

    /// Final object versions, read directly from the collected permits.
    pub open spec fn head(self) -> IMap<ObjId, SeqNum> {
        IMap::new(
            |obj: ObjId| self.permits.contains_key(obj),
            |obj: ObjId| self.permits[obj].version(),
        )
    }

    /// Final protocol states represented by the collected permits.
    pub open spec fn terminal_objects(self) -> IMap<ObjId, gsm::ObjectVersion::State> {
        IMap::new(
            |obj: ObjId| self.permits.contains_key(obj),
            |obj: ObjId| self.permits[obj].state(),
        )
    }
}

impl VdcState {
    pub open spec fn final_state(self, terminal_permits: TerminalPermits) -> ExecutionState {
        ExecutionState {
            object_versions: terminal_permits.head(),
            executed_tasks: self.completed(),
        }
    }

    /// Local ownership facts established by terminal permission collection; no reference-log premise.
    pub open spec fn terminal_matches(self, terminal_permits: TerminalPermits) -> bool {
        &&& terminal_permits.wf()
        &&& terminal_permits.permits.dom() == self.claimed_terminal_objects()
        &&& forall|obj: ObjId| #[trigger]
            terminal_permits.permits.contains_key(obj) ==> self.registered().contains_key(obj)
                && self.auth_ids().contains_key(obj) && terminal_permits.permits[obj].auth_id
                == self.auth_ids()[obj] && terminal_permits.permits[obj].version()
                == self.registered()[obj]
    }

    /// Counts follow from registration history; completion requires successful joins.
    pub proof fn finish(tracked &self, tracked terminal_permits: &TerminalPermits)
        requires
            self.wf(),
            self.is_closed(),
            self.completed() == log_task_ids(self.log()),
            self.claimed_terminal_objects() == self.registered().dom(),
            self.terminal_matches(*terminal_permits),
        ensures
            self.final_state(*terminal_permits) == sequential_execution(self.log()),
            gsm::well_formed(terminal_permits.terminal_objects()),
            gsm::head(terminal_permits.terminal_objects()) == sequential_execution(
                self.log(),
            ).object_versions,
    {
        lemma_sequential_execution_well_formed(self.log());
        assert(self.final_state(*terminal_permits).well_formed()) by {
            assert forall|obj: ObjId| #[trigger]
                terminal_permits.head().contains_key(obj) implies terminal_permits.head()[obj].value
                > INITIAL_VERSION by {
                assert(self.registered().contains_key(obj));
                assert(access_count(self.log(), obj) > 0);
            }
        }
        lemma_terminal_permits_refine_sequential(terminal_permits, self.completed(), self.log());
        assert(gsm::head(terminal_permits.terminal_objects()) =~= terminal_permits.head());
    }
}

/// Algebraic bridge used by `VdcState::finish` after its owned history,
/// successful joins, and terminal permission collection have established these premises.
/// This helper is not a standalone runtime-to-log theorem.
pub(crate) proof fn lemma_terminal_permits_refine_sequential(
    tracked terminal_permits: &TerminalPermits,
    completed_tasks: ISet<TaskId>,
    log: Seq<Transaction>,
)
    requires
        terminal_permits.wf(),
        log_well_formed(log),
        completed_tasks == log_task_ids(log),
        sequential_execution(log).well_formed(),
        (ExecutionState {
            object_versions: terminal_permits.head(),
            executed_tasks: completed_tasks,
        }).well_formed(),
        forall|obj: ObjId| #![auto] INITIAL_VERSION + access_count(log, obj) <= MAX_VERSION,
        // Established by the controller history and terminal permission collection:
        forall|obj: ObjId|
            #![auto]
            terminal_permits.permits.contains_key(obj)
                ==> terminal_permits.permits[obj].version().value == INITIAL_VERSION + access_count(
                log,
                obj,
            ),
        // Coverage of every accessed object:
        forall|obj: ObjId|
            #![auto]
            access_count(log, obj) > 0 ==> terminal_permits.permits.contains_key(obj),
    ensures
        (ExecutionState {
            object_versions: terminal_permits.head(),
            executed_tasks: completed_tasks,
        }) == sequential_execution(log),
{
    broadcast use group_imap_lemmas;

    let final_state = ExecutionState {
        object_versions: terminal_permits.head(),
        executed_tasks: completed_tasks,
    };
    assert(head_matches_access_counts(final_state, log)) by {
        assert forall|obj: ObjId|
            #![auto]
            INITIAL_VERSION + access_count(log, obj) <= MAX_VERSION implies head_version(
            final_state.object_versions,
            obj,
        ).value == INITIAL_VERSION + access_count(log, obj) by {
            if terminal_permits.permits.contains_key(obj) {
                assert(final_state.object_versions.contains_key(obj));
                assert(final_state.object_versions[obj] == terminal_permits.permits[obj].version());
            } else {
                // coverage contrapositive: no permit ==> access_count == 0
                assert(access_count(log, obj) == 0);
                assert(!final_state.object_versions.contains_key(obj));
            }
        }
    }
    lemma_runtime_refines_sequential(final_state, log);
}

impl Authorities {
    /// Create shared authority handles and the initial permits for controller registration.
    /// Each initial permit owns its object's value from the store's genesis.
    pub proof fn new<V>(
        init_head: IMap<ObjId, SeqNum>,
        tracked genesis: &mut StoreGenesis<V>,
    ) -> (tracked result: (Self, IMap<ObjId, Permit>))
        requires
            init_head.dom().finite(),
            init_head.dom().subset_of(old(genesis).unminted()),
            forall|obj: ObjId|
                #![auto]
                init_head.contains_key(obj) ==> init_head[obj].value == INITIAL_VERSION,
        ensures
            genesis.store_id() == old(genesis).store_id(),
            genesis.initial() == old(genesis).initial(),
            genesis.unminted() == old(genesis).unminted().difference(init_head.dom()),
            result.0.store_id == genesis.store_id(),
            result.0.wf(),
            result.0.handles.dom() == init_head.dom(),
            result.1.dom() == init_head.dom(),
            forall|obj: ObjId|
                #![auto]
                init_head.contains_key(obj) ==> result.0.handles.contains_key(obj)
                    && result.1.contains_key(obj) && result.0.handles[obj].constant().0 == obj
                    && result.0.handles[obj].constant().1 == result.1[obj].auth_id
                    && result.1[obj].obj == obj && result.1[obj].version() == init_head[obj]
                    && result.1[obj].wf() && result.1[obj].object.value::<V>()
                    == genesis.initial().get(obj),
        decreases init_head.len(),
    {
        broadcast use group_imap_lemmas;
        broadcast use group_iset_lemmas;

        if init_head.len() == 0 {
            assert(genesis.unminted() =~= genesis.unminted().difference(init_head.dom()));
            (
                Self { handles: IMap::tracked_empty(), store_id: genesis.store_id() },
                IMap::tracked_empty(),
            )
        } else {
            let obj = init_head.dom().choose();
            let version = init_head[obj];
            let rest = init_head.remove(obj);
            init_head.lemma_remove_key_len(obj);
            let tracked (mut authorities, mut permits) = Self::new(rest, genesis);
            let tracked (inv, permit) = init_obj_invariant(genesis, obj, version, obj.id as int);
            let tracked handle = Arc::new(inv);
            authorities.handles.tracked_insert(obj, handle);
            permits.tracked_insert(obj, permit);
            assert forall|o: ObjId|
                #![auto]
                init_head.contains_key(o) implies authorities.handles.contains_key(o)
                && permits.contains_key(o) && authorities.handles[o].constant().0 == o
                && authorities.handles[o].constant().1 == permits[o].auth_id && permits[o].obj == o
                && permits[o].version() == init_head[o] && permits[o].wf()
                && permits[o].object.value::<V>() == genesis.initial().get(o) by {
                if o != obj {
                    assert(rest.contains_key(o));
                    assert(rest[o] == init_head[o]);
                }
            }
            assert(genesis.unminted() =~= old(genesis).unminted().difference(init_head.dom()));
            (authorities, permits)
        }
    }
}

} // verus!
