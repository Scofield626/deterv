// Copyright (c) Mysten Labs, Inc.
// SPDX-License-Identifier: Apache-2.0
//! Trusted runtime store abstraction for exec-level `commit_effects`.
use std::vec::Vec;

use super::types::{ObjId, SeqNum};
use vstd::map::Map;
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

/// Trusted proof token attesting to the store's contents after a write.
///
/// Produced *only* by [`StoreHandle::apply`]: it is the runtime's promise that
/// the physical store now maps each written object to the value supplied. This
/// is the value-refinement's trust boundary — the framework trusts the store to
/// perform the write, and `apply` hands back a ghost reflection of that fact.
///
/// It is a fresh tracked token rather than a claim about a `&self` view, so it
/// avoids the unsoundness of asserting that a shared `&self` store's spec view
/// changed in place.
#[verifier::external_body]
#[verifier::reject_recursive_types(V)]
pub tracked struct StoreWitness<V> {
    _marker: std::marker::PhantomData<V>,
}

impl<V> StoreWitness<V> {
    /// The store contents this witness attests to.
    pub uninterp spec fn store_map(self) -> Map<ObjId, V>;

    /// Project a per-slot witness for one written object at its new version.
    ///
    /// Trusted: writes to a single object are serialized by the per-object
    /// access-permit chain, so the value an object holds at a given version is
    /// well-defined — `committed_store_value(obj, version)`. Having a
    /// `StoreWitness` (only obtainable from `apply`) is the evidence that this
    /// committer produced that version, so it may mint the slot witness.
    #[verifier::external_body]
    pub proof fn project_slot(tracked &self, obj: ObjId, version: SeqNum) -> (tracked w:
        StoreSlotWitness<V>)
        ensures
            w.obj() == obj,
            w.version() == version,
    {
        StoreSlotWitness { _marker: std::marker::PhantomData }
    }
}

/// The value object `obj` holds once it reaches `version`.
///
/// A pure function of `(obj, version)`: writes to one object are serialized by
/// its access-permit chain, so each version has exactly one committed value.
/// Phase 5 connects this to the log-level `ref_val` / `value_execution`.
pub uninterp spec fn committed_store_value<V>(obj: ObjId, version: SeqNum) -> V;

/// Per-slot witness handed from a producer to the successor through an
/// `AuthorityCell`: evidence that the store holds `committed_store_value(obj,
/// version)` for this slot. The consumer withdraws it to learn the value it is
/// about to read.
#[verifier::external_body]
#[verifier::reject_recursive_types(V)]
pub tracked struct StoreSlotWitness<V> {
    _marker: std::marker::PhantomData<V>,
}

impl<V> StoreSlotWitness<V> {
    pub uninterp spec fn obj(self) -> ObjId;

    pub uninterp spec fn version(self) -> SeqNum;

    /// The witnessed value: the committed value of this object at this version.
    pub open spec fn value(self) -> V {
        committed_store_value::<V>(self.obj(), self.version())
    }
}

/// Typestate marker: the framework holds this — full access including `apply`.
pub struct ReadWrite;

#[verifier::external_trait_specification]
pub trait ExCommitStore: Send + Sync {
    type ExternalTraitSpecificationFor: CommitStore;

    type Value: Send;

    fn store_apply(&self, task_id: u64, writes: &[(ObjId, Self::Value)]);

    fn store_read(&self, obj: &ObjId) -> Option<Self::Value>;
}

/// Runtime store owned by the framework. Tasks borrow an access-checked
/// `TaskStore` facade; backend aliases must obey the no-bypass contract.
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

    /// Trusted runtime apply call.  Only available on `ReadWrite` handles.
    ///
    /// Returns a [`StoreWitness`] attesting to the written values. This
    /// postcondition is what makes the physical write *load-bearing*: nothing
    /// downstream can reconstruct the witness without this call actually
    /// running.
    ///
    /// The value claim is stated only for keys that occur **once** in
    /// `writes`. An unconditional claim would be contradictory (hence unsound)
    /// for duplicate keys — `[(x, 1), (x, 2)]` would yield
    /// `store_map[x] == 1 && store_map[x] == 2` — and `writes` comes from an
    /// arbitrary user task body, so uniqueness cannot be a `requires` here.
    /// Duplicated keys simply produce no witness claim.
    #[verifier::external_body]
    pub(crate) fn apply(&self, task_id: u64, writes: &Vec<(ObjId, S::Value)>) -> (witness: Tracked<
        StoreWitness<S::Value>,
    >)
        ensures
            forall|i: int|
                #![trigger writes@[i]]
                0 <= i < writes.len() && (forall|j: int|
                    0 <= j < writes.len() && #[trigger] writes@[j].0 == writes@[i].0 ==> j == i)
                    ==> witness@.store_map().contains_key(writes@[i].0)
                    && witness@.store_map()[writes@[i].0] == writes@[i].1,
    {
        self.inner.store_apply(task_id, writes.as_slice());
        Tracked::assume_new()
    }

    /// Trusted runtime read call.
    #[verifier::external_body]
    pub fn read(&self, obj: &ObjId) -> (result: Option<S::Value>) {
        self.inner.store_read(obj)
    }
}

/// Trusted failure shell: a rejected task panics before reading or committing.
#[verifier::external_body]
pub(crate) fn reject_access() -> ! {
    panic!("access outside declared access set")
}

/// Borrowed task facade. Every read checks the declared access set.
#[verifier::reject_recursive_types(S)]
pub struct TaskStore<'a, S: CommitStore> {
    store: &'a StoreHandle<S, ReadWrite>,
    access: &'a Vec<(ObjId, SeqNum)>,
}

impl<'a, S: CommitStore> TaskStore<'a, S> {
    pub(crate) fn new(
        store: &'a StoreHandle<S, ReadWrite>,
        access: &'a Vec<(ObjId, SeqNum)>,
    ) -> Self {
        Self { store, access }
    }

    pub fn read(&self, obj: &ObjId) -> Option<S::Value> {
        if !access_contains(self.access, obj) {
            reject_access();
        }
        self.store.read(obj)
    }
}

pub fn access_contains(access: &Vec<(ObjId, SeqNum)>, obj: &ObjId) -> (found: bool)
    ensures
        found == write_data_objs(access@).contains(*obj),
{
    let mut i = 0;
    while i < access.len()
        invariant
            i <= access.len(),
            forall|j: int| 0 <= j < i ==> #[trigger] access@[j].0 != *obj,
        decreases access.len() - i,
    {
        if access[i].0.id == obj.id {
            return true;
        }
        i += 1;
    }
    false
}

/// Validate effects before entering the permission-gated commit boundary.
pub fn writes_within_access<V>(writes: &Vec<(ObjId, V)>, access: &Vec<(ObjId, SeqNum)>) -> (valid:
    bool)
    ensures
        valid ==> write_data_objs(writes@).subset_of(write_data_objs(access@)),
{
    let mut i = 0;
    while i < writes.len()
        invariant
            i <= writes.len(),
            forall|j: int|
                0 <= j < i ==> write_data_objs(access@).contains(#[trigger] writes@[j].0),
        decreases writes.len() - i,
    {
        if !access_contains(access, &writes[i].0) {
            return false;
        }
        i += 1;
    }
    true
}

/// Project object IDs from runtime write data.
pub open spec fn write_data_objs<V>(writes: Seq<(ObjId, V)>) -> Set<ObjId> {
    Set::new(|obj: ObjId| exists|i: int| 0 <= i < writes.len() && #[trigger] writes[i].0 == obj)
}

} // verus!
