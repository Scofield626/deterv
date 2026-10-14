//! Controller construction and task-ID allocation for one execution run.
use std::collections::HashMap;

use super::cells::AuthorityCellEntry;
use super::history::VdcState;
use crate::framework::spec::sequential::Transaction;
use crate::framework::types::*;
use vstd::imap::IMap;
use vstd::iset::ISet;
use vstd::prelude::*;

verus! {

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
/// The trusted interface assumes this is the run's only VDC.
/// Use its returned history, task IDs, and completion evidence only within that run.
pub struct Vdc {
    /// Each object's latest cell whose consumer has not yet been assigned.
    pub(super) map: HashMap<ObjId, AuthorityCellEntry>,
    next_id: u64,
}

impl Vdc {
    pub closed spec fn next_id(&self) -> u64 {
        self.next_id
    }

    /// Every allocated task ID is below the next unused ID.
    pub open spec fn allocations_wf(&self, state: VdcState) -> bool {
        forall|id: TaskId| #[trigger]
            state.allocated_task_ids().contains(id) ==> id < self.next_id()
    }

    /// Create the exclusively owned controller and its tracked history together.
    pub fn new() -> (result: (Self, Tracked<VdcState>))
        ensures
            result.1@.wf(),
            result.0.allocations_wf(result.1@),
            !result.1@.is_closed(),
            result.1@.claimed_terminal_objects() == ISet::<ObjId>::empty(),
            result.1@.registered() == IMap::<ObjId, SeqNum>::empty(),
            result.1@.log() == Seq::<Transaction>::empty(),
            result.1@.completed() == ISet::<TaskId>::empty(),
            result.1@.allocated_task_ids() == ISet::<TaskId>::empty(),
            result.1@.auth_ids() == IMap::<ObjId, AuthorityId>::empty(),
    {
        (Vdc { map: HashMap::new(), next_id: 0 }, Tracked(VdcState::empty()))
    }

    /// Allocate without wraparound. Exhaustion leaves the history unchanged.
    pub fn next_task_id_with_state(&mut self, Tracked(state): Tracked<&mut VdcState>) -> (result:
        Option<VTaskId>)
        requires
            old(state).wf(),
            old(self).allocations_wf(*old(state)),
            !old(state).is_closed(),
        ensures
            state.wf(),
            self.allocations_wf(*state),
            !state.is_closed(),
            state.registered() == old(state).registered(),
            state.log() == old(state).log(),
            state.completed() == old(state).completed(),
            state.auth_ids() == old(state).auth_ids(),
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
