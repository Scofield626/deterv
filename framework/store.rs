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

/// Typestate marker: the task body receives this — read-only access, no `apply`.
pub struct ReadOnly;

/// Typestate marker: the framework holds this — full access including `apply`.
pub struct ReadWrite;

#[verifier::external_trait_specification]
pub trait ExCommitStore: Send + Sync {
    type ExternalTraitSpecificationFor: CommitStore;

    type Value: Send;

    fn store_apply(&self, task_id: u64, writes: &[(ObjId, Self::Value)]);

    fn store_read(&self, obj: &ObjId) -> Option<Self::Value>;
}

/// Verus-visible wrapper around a trusted runtime store, parameterized by
/// a typestate marker (`ReadOnly` or `ReadWrite`) that controls which
/// operations the holder can perform.
///
/// `ReadOnly`  — exposes only `read()`; passed to the task body.
/// `ReadWrite` — exposes `apply()` and `read()`; held by the framework.
///
/// Since `Mode` is a phantom type parameter, both variants have identical
/// runtime representation — converting between them is zero-cost.
#[verifier::external_body]
#[verifier::reject_recursive_types(S)]
#[verifier::reject_recursive_types(Mode)]
pub struct StoreHandle<S: CommitStore, Mode> {
    inner: S,
    _mode: std::marker::PhantomData<Mode>,
}

impl<S: CommitStore> StoreHandle<S, ReadWrite> {
    #[verifier::external_body]
    pub fn new(store: S) -> (h: Self) {
        StoreHandle { inner: store, _mode: std::marker::PhantomData }
    }

    /// Trusted typestate-only borrow from `ReadWrite` to `ReadOnly`.
    ///
    /// `Mode` is represented only by `PhantomData`, so this reuses the same
    /// concrete store object while narrowing the exposed API surface to
    /// `read()` only. The cast remains trusted because Verus does not verify
    /// Rust layout compatibility across typestate instantiations.
    #[verifier::external_body]
    pub fn as_read_only(&self) -> (result: &StoreHandle<S, ReadOnly>) {
        #[allow(unsafe_code)]
        unsafe { &*(self as *const StoreHandle<S, ReadWrite> as *const StoreHandle<S, ReadOnly>) }
    }

    /// Trusted runtime apply call.  Only available on `ReadWrite` handles.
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

impl<S: CommitStore> StoreHandle<S, ReadOnly> {
    /// Trusted runtime read call.
    #[verifier::external_body]
    pub fn read(&self, obj: &ObjId) -> (result: Option<S::Value>) {
        self.inner.store_read(obj)
    }
}

/// Project object IDs from runtime write data.
pub open spec fn write_data_objs<V>(writes: Seq<(ObjId, V)>) -> Set<ObjId> {
    Set::new(|obj: ObjId| exists|i: int| 0 <= i < writes.len() && #[trigger] writes[i].0 == obj)
}

} // verus!
