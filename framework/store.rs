// Copyright (c) Mysten Labs, Inc.
// SPDX-License-Identifier: Apache-2.0
//! Trusted runtime store abstraction for exec-level `commit_effects`.
use std::vec::Vec;

use super::types::ObjId;
use vstd::prelude::*;
use vstd::seq::Seq;
use vstd::set::Set;

/// User-implemented storage backend.
///
/// The framework verifies dependency ordering and ghost-state evolution, while
/// trusting the store implementation to apply and serve concrete values.
pub trait CommitStore: Send + Sync {
    type Value: Send;

    /// Apply a task's writes to the runtime store.
    fn store_apply(&self, task_id: u64, writes: &[(ObjId, Self::Value)]);

    /// Read an object's current runtime value.
    fn store_read(&self, obj: &ObjId) -> Option<Self::Value>;
}

verus! {

#[verifier::external_trait_specification]
pub trait ExCommitStore: Send + Sync {
    type ExternalTraitSpecificationFor: CommitStore;

    type Value: Send;

    fn store_apply(&self, task_id: u64, writes: &[(ObjId, Self::Value)]);

    fn store_read(&self, obj: &ObjId) -> Option<Self::Value>;
}

/// Verus-visible wrapper around a trusted runtime store.
#[verifier::external_body]
#[verifier::reject_recursive_types(S)]
pub struct StoreHandle<S: CommitStore> {
    inner: S,
}

impl<S: CommitStore> StoreHandle<S> {
    #[verifier::external_body]
    pub fn new(store: S) -> (h: Self) {
        StoreHandle { inner: store }
    }

    /// Trusted runtime apply call.
    #[verifier::external_body]
    pub fn apply(&self, task_id: u64, writes: &Vec<(ObjId, S::Value)>) {
        self.inner.store_apply(task_id, writes.as_slice());
    }

    /// Trusted runtime read call.
    #[verifier::external_body]
    pub fn read(&self, obj: &ObjId) -> (result: Option<S::Value>) {
        self.inner.store_read(obj)
    }
}

/// Project object IDs from runtime write data.
pub open spec fn write_data_objs<V>(writes: Seq<(ObjId, V)>) -> Set<ObjId> {
    Set::new(|obj: ObjId| exists|i: int| 0 <= i < writes.len() && writes[i].0 == obj)
}

} // verus!
