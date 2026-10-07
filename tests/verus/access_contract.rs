#[path = "../../framework/mod.rs"]
pub mod framework;
#[path = "../../verified_rt/mod.rs"]
pub mod verified_rt;

use framework::commit::commit_effects_concurrent;
use framework::permissions::{AccessPermit, AccessPermitList, ObjInvariant};
use framework::store::{write_data_objs, ReadWrite, StoreHandle, TaskStore};
use framework::types::{ObjId, SeqNum};
use std::sync::Arc;
use verified_rt::store::InMemoryStore;
use vstd::prelude::*;

verus! {

pub fn snapshot_borrows_permits(
    store: &StoreHandle<InMemoryStore<u64>, ReadWrite>,
    access: &Vec<(ObjId, SeqNum)>,
    permits: AccessPermitList,
    obj: &ObjId,
)
    requires
        permits.wf(),
        permits.objs() == write_data_objs(access@),
{
    let view = TaskStore::new(store, access, Tracked(&permits));
    #[cfg(reject_snapshot_handoff)]
    let _moved = permits;
    let first = view.read(obj);
    let second = view.read(obj);
    assert(first == second);
}

pub fn write_without_permit(store: &StoreHandle<InMemoryStore<u64>, ReadWrite>) {
    let tracked permits = Seq::<AccessPermit>::tracked_empty();
    let tracked invariants = Seq::<Arc<ObjInvariant>>::tracked_empty();
    let permits = AccessPermitList { len: 0, permits: Tracked(permits) };
    let mut writes = Vec::new();
    #[cfg(reject_unpermitted_write)]
    writes.push((ObjId { id: 99 }, 42));
    let _ = commit_effects_concurrent(store, 0, &writes, Tracked(invariants), permits);
}

} // verus!
