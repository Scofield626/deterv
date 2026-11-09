//! A task's successor slots and the committed-writes contract its worker proves.
use crate::framework::spec::task::{apply_writes, reads_determine_output, TaskSemantics};
use crate::framework::store::{CommitStore, ReadWrite, StoreHandle};
use crate::framework::types::*;
use vstd::imap::IMap;
use vstd::prelude::*;

verus! {

/// Successor slots are the declared objects at their next versions, each with an authority.
pub(super) open spec fn successor_slots(
    outputs: IMap<ObjKey, InstanceId>,
    versions: IMap<ObjId, SeqNum>,
    auth_ids: IMap<ObjId, AuthorityId>,
) -> bool {
    &&& forall|slot: ObjKey| #[trigger]
        outputs.contains_key(slot) <==> versions.contains_key(slot.0) && slot.1
            == versions[slot.0].next_spec()
    &&& forall|obj: ObjId| #[trigger]
        versions.contains_key(obj) ==> versions[obj].can_advance() && auth_ids.contains_key(obj)
}

/// What a worker proves before it completes: the task's output depends only on its declared
/// objects, and at each one's next version the store holds the task's writes applied to its inputs.
pub open spec fn committed<S: CommitStore, R>(
    store: StoreHandle<S, ReadWrite>,
    auth_ids: IMap<ObjId, AuthorityId>,
    versions: IMap<ObjId, SeqNum>,
    task: TaskSemantics<S::Value, R>,
) -> bool {
    let inputs = store.values_at(auth_ids, versions);
    &&& reads_determine_output(task, inputs, versions.dom())
    &&& store.values_at(auth_ids, versions.map_values(|v: SeqNum| v.next_spec())) == apply_writes(
        inputs,
        task(inputs).writes,
    )
}

} // verus!
