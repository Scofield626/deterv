//! Application evidence returned after a worker publishes its successor permits.
//! Private fields prevent workers from fabricating completion without an application witness.
use std::sync::Arc;
use std::vec::Vec;

use crate::framework::commit::CommittedEffects;
use crate::framework::permissions::{permit_for, PermitList};
use crate::framework::store::holds_all;
use crate::framework::types::*;
use crate::verified_rt::authority_cell::{cell_ids, distinct_slots, AuthorityCell, Receipt};
use crate::verified_rt::authority_protocol::AuthorityProtocol;
use vstd::imap::IMap;
use vstd::prelude::*;
use vstd::seq::Seq;

verus! {

/// Application evidence returned after the worker publishes successor permits.
/// It holds one publication receipt per successor cell, keyed by slot.
pub tracked struct TaskCompletion {
    ghost task_id: TaskId,
    tracked receipts: IMap<ObjKey, Receipt>,
}

impl TaskCompletion {
    pub closed spec fn task_id(self) -> TaskId {
        self.task_id
    }

    /// The instance id of each published successor cell, keyed by slot.
    pub closed spec fn outputs(self) -> IMap<ObjKey, InstanceId> {
        IMap::new(
            |slot: ObjKey| self.receipts.contains_key(slot),
            |slot: ObjKey| self.receipts[slot].inst_id(),
        )
    }

    /// Hand the receipts to the coordinator's history.
    pub(crate) proof fn into_receipts(tracked self) -> (tracked receipts: IMap<ObjKey, Receipt>)
        ensures
            receipts.dom() == self.outputs().dom(),
            forall|slot: ObjKey| #[trigger]
                receipts.contains_key(slot) ==> receipts[slot].inst_id() == self.outputs()[slot],
    {
        self.receipts
    }
}

pub(super) fn publish_successor_cells<V>(
    cells: &Vec<Arc<AuthorityCell>>,
    Tracked(publish_caps_in): Tracked<Seq<AuthorityProtocol::publish_cap>>,
    committed: CommittedEffects<V>,
    Ghost(store_id): Ghost<int>,
    Ghost(task_id): Ghost<TaskId>,
    Ghost(writes): Ghost<Seq<(ObjId, V)>>,
) -> (done: Tracked<TaskCompletion>)
    requires
        committed.matches(store_id, task_id, writes),
        cells.len() == publish_caps_in.len(),
        cells.len() == committed.permits().view().len(),
        forall|i: int|
            #![trigger publish_caps_in[i].instance_id()]
            0 <= i < cells.len() ==> publish_caps_in[i].instance_id() == cells@[i].inst_id(),
        forall|i: int|
            #![auto]
            0 <= i < cells.len() ==> cells@[i].instance_id() == store_id
                && committed.permits().view()[i].obj == cells@[i].slot().0
                && committed.permits().view()[i].version() == cells@[i].slot().1
                && committed.permits().view()[i].auth_id == cells@[i].auth_id(),
        holds_all(store_id, committed.permits().view()),
        distinct_slots(cells@),
    ensures
        done@.task_id() == task_id,
        done@.outputs() == cell_ids(cells@),
{
    let (advanced, Tracked(witness)) = committed.release(
        Ghost(store_id),
        Ghost(task_id),
        Ghost(writes),
    );
    let tracked mut publish_caps = publish_caps_in;
    let tracked mut receipts = IMap::<ObjKey, Receipt>::tracked_empty();
    let PermitList { len: _, permits: Tracked(mut permit_seq) } = advanced;
    let cell_len = cells.len();
    // Publish in reverse order so removing tokens preserves the remaining indices.

    let mut remaining = cell_len;
    while remaining > 0
        invariant
            remaining <= cell_len,
            cell_len == cells.len(),
            publish_caps.len() == remaining,
            permit_seq.len() == remaining,
            forall|j: int|
                #![auto]
                0 <= j < publish_caps.len() ==> publish_caps[j].instance_id()
                    == cells@[j].inst_id(),
            forall|j: int|
                #![auto]
                0 <= j < permit_seq.len() ==> permit_for(
                    permit_seq[j],
                    cells@[j].slot(),
                    cells@[j].auth_id(),
                ) && cells@[j].instance_id() == store_id,
            holds_all(store_id, permit_seq),
            distinct_slots(cells@),
            // Every published cell has its receipt, and every receipt has its cell.
            forall|j: int|
                #![trigger cells@[j].slot()]
                remaining <= j < cell_len ==> receipts.contains_key(cells@[j].slot())
                    && receipts[cells@[j].slot()].inst_id() == cells@[j].inst_id(),
            forall|slot: ObjKey| #[trigger]
                receipts.contains_key(slot) ==> exists|j: int|
                    remaining <= j < cell_len && #[trigger] cells@[j].slot() == slot,
        decreases remaining,
    {
        let tracked cap = publish_caps.tracked_pop();
        let tracked permit = permit_seq.tracked_pop();
        let Tracked(receipt) = cells[remaining - 1].publish_permit(Tracked(cap), Tracked(permit));
        proof {
            receipts.tracked_insert(cells@[remaining - 1].slot(), receipt);
        }
        remaining -= 1;
    }
    Tracked(TaskCompletion { task_id: witness.task_id(), receipts })
}

} // verus!
