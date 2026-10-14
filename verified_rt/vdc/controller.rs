//! Controller construction and task-ID allocation for one execution run.
use core::sync::atomic::{AtomicU64, Ordering};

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

/// Shared dependency controller for one execution run.
///
/// The trusted interface assumes this is the run's only VDC.
/// Use its returned history, task IDs, and completion evidence only within that run.
#[verifier::external_body]
pub struct Vdc {
    /// Cells indexed by (object ID, object version).
    pub(super) map: dashmap::DashMap<
        ObjKey,
        AuthorityCellEntry,
        crate::framework::fxhash::FxBuildHasher,
    >,
    next_id: AtomicU64,
}

impl Vdc {
    /// Create the controller and its sole mutable history capability together.
    #[verifier::external_body]
    pub fn new() -> (result: (Self, Tracked<VdcState>))
        ensures
            result.1@.wf(),
            !result.1@.is_closed(),
            result.1@.claimed_terminal_objects() == ISet::<ObjId>::empty(),
            result.1@.registered() == IMap::<ObjId, SeqNum>::empty(),
            result.1@.log() == Seq::<Transaction>::empty(),
            result.1@.completed() == ISet::<TaskId>::empty(),
            result.1@.allocated_task_ids() == ISet::<TaskId>::empty(),
            result.1@.auth_ids() == IMap::<ObjId, AuthorityId>::empty(),
    {
        (
            Vdc {
                map: dashmap::DashMap::with_hasher(crate::framework::fxhash::FxBuildHasher),
                next_id: AtomicU64::new(0),
            },
            Tracked::assume_new(),
        )
    }

    /// Allocate without wraparound. Exhaustion leaves the history unchanged.
    #[verifier::external_body]
    pub fn next_task_id_with_state(&self, Tracked(state): Tracked<&mut VdcState>) -> (result:
        Option<VTaskId>)
        requires
            old(state).wf(),
            !old(state).is_closed(),
        ensures
            state.wf(),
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
        self.next_id.fetch_update(
            Ordering::Relaxed,
            Ordering::Relaxed,
            |id| id.checked_add(1),
        ).ok().map(|id| VTaskId { id })
    }
}

} // verus!
