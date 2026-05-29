// Copyright (c) Mysten Labs, Inc.
// SPDX-License-Identifier: Apache-2.0
//! Reference in-memory runtime store for verified task execution.
use dashmap::DashMap;

use crate::framework::store::CommitStore;
use crate::framework::types::ObjId;
use vstd::prelude::*;

verus! {

/// Concurrent in-memory store backed by `DashMap`.
#[verifier::external_body]
#[verifier::reject_recursive_types(V)]
pub struct InMemoryStore<V: Clone + Send + Sync> {
    data: DashMap<ObjId, V>,
}

} // verus!
impl<V: Clone + Send + Sync> InMemoryStore<V> {
    pub fn new() -> Self {
        Self {
            data: DashMap::new(),
        }
    }
}

impl<V: Clone + Send + Sync> CommitStore for InMemoryStore<V> {
    type Value = V;

    fn store_apply(&self, _task_id: u64, writes: &[(ObjId, V)]) {
        for (obj, value) in writes {
            self.data.insert(*obj, value.clone());
        }
    }

    fn store_read(&self, obj: &ObjId) -> Option<V> {
        self.data.get(obj).map(|value| value.clone())
    }
}
