//! Controller construction and task-ID allocation for one execution run.
use crate::framework::fxhash::FxBuildHasher;
use crate::verified_rt::authority_cell::AuthorityCell;
use crate::verified_rt::authority_protocol::AuthorityProtocol;
use std::collections::HashMap;
use std::sync::Arc;

use super::cells::AuthorityCellEntry;
use super::spec::{VdcState, VdcView};
use crate::framework::spec::sequential::Transaction;
use crate::framework::store::holds;
use crate::framework::types::*;
use vstd::imap::IMap;
use vstd::iset::ISet;
use vstd::prelude::*;

verus! {

#[verifier::external_type_specification]
#[verifier::external_body]
pub struct ExFxBuildHasher(FxBuildHasher);

#[verifier::external_body]
fn new_map(capacity: usize) -> (map: HashMap<ObjId, AuthorityCellEntry, FxBuildHasher>)
    ensures
        map@ == Map::<ObjId, AuthorityCellEntry>::empty(),
{
    HashMap::with_capacity_and_hasher(capacity, FxBuildHasher)
}

/// Opaque, consumable task-ID allocation token for this execution run.
pub struct VTaskId {
    id: u64,
}

impl VTaskId {
    pub closed spec fn id(&self) -> u64 {
        self.id
    }

    pub fn get_id(&self) -> (id: u64)
        ensures
            id == self.id(),
    {
        self.id
    }
}

/// Coordinator-owned dependency controller for one execution run.
///
/// The proof scope assumes this is the run's only VDC.
/// Use its returned history, task IDs, and completion evidence only within that run.
pub struct Vdc {
    /// Each object's latest cell whose consumer has not yet been assigned.
    pub(super) map: HashMap<ObjId, AuthorityCellEntry, FxBuildHasher>,
    pub(super) next_id: u64,
}

impl Vdc {
    /// Move the sole consumer capability out of the registry; publication may still be pending.
    pub(super) fn claim_consumer(&mut self, slot: ObjKey) -> (entry: AuthorityCellEntry)
        requires
            old(self).pending().contains_key(slot.0),
            old(self).pending()[slot.0].slot() == slot,
        ensures
            self.next_id() == old(self).next_id(),
            self.pending() == old(self).pending().remove(slot.0),
            entry.cell == old(self).pending()[slot.0],
            entry.take_cap@.instance_id() == entry.cell.inst_id(),
            entry.take_cap@.value(),
    {
        proof {
            // Trust ObjId's derived Hash, Eq, and Clone, and FxBuildHasher's hashers.
            assume(vstd::std_specs::hash::obeys_key_model::<ObjId>());
            assume(vstd::std_specs::hash::builds_valid_hashers::<FxBuildHasher>());
        }
        let entry = self.map.remove(&slot.0).unwrap();
        proof {
            use_type_invariant(&entry);
        }
        entry
    }

    /// Create one handoff of `store` and retain its consumer capability until the next claim.
    pub(super) fn create_successor(
        &mut self,
        slot: ObjKey,
        auth_id: Ghost<AuthorityId>,
        store: Ghost<int>,
    ) -> (result: (Arc<AuthorityCell>, Tracked<AuthorityProtocol::publish_cap>))
        requires
            !old(self).pending().contains_key(slot.0),
        ensures
            self.next_id() == old(self).next_id(),
            self.pending() == old(self).pending().insert(slot.0, result.0),
            result.0.slot() == slot,
            result.0.store() == store@,
            result.0.auth_id() == auth_id@,
            result.1@.instance_id() == result.0.inst_id(),
    {
        let (cell, publish_cap, take_cap) = AuthorityCell::new(slot.0, slot.1, auth_id, store);
        let cell = Arc::new(cell);
        proof {
            // Trust ObjId's derived Hash, Eq, and Clone, and FxBuildHasher's hashers.
            assume(vstd::std_specs::hash::obeys_key_model::<ObjId>());
            assume(vstd::std_specs::hash::builds_valid_hashers::<FxBuildHasher>());
        }
        self.map.insert(slot.0, AuthorityCellEntry { cell: cell.clone(), take_cap });
        (cell, publish_cap)
    }

    /// Exactly the latest unclaimed handoff for each registered object, with its recorded identity,
    /// in a cell of `store`.
    pub open spec fn pending_matches(
        &self,
        versions: IMap<ObjId, SeqNum>,
        auth_ids: IMap<ObjId, AuthorityId>,
        ids: IMap<ObjKey, InstanceId>,
        store: int,
    ) -> bool {
        forall|obj: ObjId|
            #![trigger self.pending().contains_key(obj)]
            {
                &&& self.pending().contains_key(obj) <==> versions.contains_key(obj)
                &&& self.pending().contains_key(obj) ==> {
                    &&& auth_ids.contains_key(obj)
                    &&& self.pending()[obj].slot() == (obj, versions[obj])
                    &&& self.pending()[obj].auth_id() == auth_ids[obj]
                    &&& self.pending()[obj].store() == store
                    &&& ids.contains_key((obj, versions[obj]))
                    &&& self.pending()[obj].inst_id() == ids[(obj, versions[obj])]
                }
            }
    }

    /// The pending cells are the state's, in `store`, which holds each object's initial version.
    pub open spec fn cells_match(&self, state: VdcState, store: int) -> bool {
        &&& self.pending_matches(state.registered(), state.auth_ids(), state.cells(), store)
        &&& forall|obj: ObjId| #[trigger]
            state.auth_ids().contains_key(obj) ==> holds(
                store,
                state.auth_ids()[obj],
                obj,
                SeqNum { value: INITIAL_VERSION },
            )
    }

    /// Concrete entries projected to their shared handoff cells.
    pub closed spec fn pending(&self) -> Map<ObjId, Arc<AuthorityCell>> {
        self.map@.map_values(|entry: AuthorityCellEntry| entry.cell)
    }

    pub closed spec fn next_id(&self) -> u64 {
        self.next_id
    }

    /// Every allocated task ID is below the next unused ID.
    pub open spec fn allocations_wf(&self, state: VdcState) -> bool {
        forall|id: TaskId| #[trigger]
            state.allocated_task_ids().contains(id) ==> id < self.next_id()
    }

    /// Create the controller and its tracked history, reserving entries for distinct objects.
    pub(crate) fn with_capacity(capacity: usize) -> (result: (Self, Tracked<VdcState>))
        ensures
            result.1@.wf(),
            result.0.allocations_wf(result.1@),
            forall|obj: ObjId| !result.0.pending().contains_key(obj),
            !result.1@.is_closed(),
            result.1@.registered() == IMap::<ObjId, SeqNum>::empty(),
            result.1@.log() == Seq::<Transaction>::empty(),
            result.1@.completed() == ISet::<TaskId>::empty(),
            result.1@.allocated_task_ids() == ISet::<TaskId>::empty(),
            result.1@.auth_ids() == IMap::<ObjId, AuthorityId>::empty(),
    {
        let controller = Vdc { map: new_map(capacity), next_id: 0 };
        (controller, Tracked(VdcState::empty()))
    }

    /// Allocate without wraparound. Exhaustion leaves the history unchanged.
    pub(crate) fn next_task_id(&mut self, Tracked(state): Tracked<&mut VdcState>) -> (result:
        Option<VTaskId>)
        requires
            old(state).wf(),
            old(self).allocations_wf(*old(state)),
            !old(state).is_closed(),
        ensures
            state.wf(),
            self.allocations_wf(*state),
            self.pending() == old(self).pending(),
            state@ == (VdcView { allocated_task_ids: state@.allocated_task_ids, ..old(state)@ }),
            match result {
                Some(task) => !old(state).allocated_task_ids().contains(task.id())
                    && state.allocated_task_ids() == old(state).allocated_task_ids().insert(
                    task.id(),
                ),
                None => state.allocated_task_ids() == old(state).allocated_task_ids(),
            },
    {
        let id = self.next_id;
        if id == u64::MAX {
            None
        } else {
            self.next_id = id + 1;
            proof {
                state.record_allocation(id);
            }
            Some(VTaskId { id })
        }
    }
}

} // verus!
