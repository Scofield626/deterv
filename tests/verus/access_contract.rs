// Copyright (c) Mysten Labs, Inc.
// SPDX-License-Identifier: Apache-2.0
#[path = "../../framework/mod.rs"]
pub mod framework;
#[path = "../../verified_rt/mod.rs"]
pub mod verified_rt;

use framework::concurrent_boundary::commit_effects_concurrent;
use framework::concurrent_ghost::{AccessPermit, AccessPermitList, ObjInvariant};
use framework::store::{ReadWrite, StoreHandle};
use framework::types::ObjId;
use std::sync::Arc;
use verified_rt::store::InMemoryStore;
use vstd::prelude::*;

verus! {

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
