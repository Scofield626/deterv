#[path = "../../framework/mod.rs"]
pub mod framework;
#[path = "../../verified_rt/mod.rs"]
pub mod verified_rt;

use framework::commit::commit_effects_concurrent;
use framework::permissions::{ObjInvariant, Permit, PermitList};
use framework::store::{ReadWrite, StoreHandle};
use framework::types::ObjId;
use std::sync::Arc;
use verified_rt::store::InMemoryStore;
use vstd::prelude::*;

verus! {

pub fn write_without_permit(store: &StoreHandle<InMemoryStore<u64>, ReadWrite>) {
    let tracked permits = Seq::<Permit>::tracked_empty();
    let tracked invariants = Seq::<Arc<ObjInvariant>>::tracked_empty();
    let permits = PermitList { len: 0, permits: Tracked(permits) };
    let mut writes = Vec::new();
    #[cfg(reject_unpermitted_write)]
    writes.push((ObjId { id: 99 }, 42));
    let _ = commit_effects_concurrent(store, 0, &writes, Tracked(invariants), permits);
}

} // verus!
