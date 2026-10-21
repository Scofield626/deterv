//! Store handles for exec-level `commit_effects` and versioned optimistic epochs.
use std::vec::Vec;

use super::permissions::PermitList;
use super::spec::versions::head_version;
use super::types::{ObjId, SeqNum, TaskId};
use vstd::imap::IMap;
use vstd::iset::ISet;
use vstd::prelude::*;
use vstd::seq::Seq;

pub use super::commit_store::{CommitStore, VersionedCommitStore};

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
    pub uninterp spec fn store_id(self) -> int;

    pub uninterp spec fn task_id(self) -> TaskId;

    /// Exact ordered writes, including duplicate keys and empty batches.
    pub uninterp spec fn writes(self) -> Seq<(ObjId, V)>;

    /// A historical snapshot, not ownership of these permits.
    pub uninterp spec fn input_permits(self) -> PermitList;

    pub open spec fn matches(
        self,
        store_id: int,
        task_id: TaskId,
        writes: Seq<(ObjId, V)>,
    ) -> bool {
        &&& self.store_id() == store_id
        &&& self.task_id() == task_id
        &&& self.writes() == writes
    }

    /// The store contents this witness attests to.
    pub uninterp spec fn store_map(self) -> IMap<ObjId, V>;
}

/// Typestate marker: the framework holds this — full access including `apply`.
pub struct ReadWrite;

/// Typestate marker for optimistic epochs: reads return versions; only the runtime writes.
pub struct Versioned;

#[verifier::external_trait_specification]
pub trait ExCommitStore: Send + Sync {
    type ExternalTraitSpecificationFor: CommitStore;

    type Value: Send;

    fn store_apply(&self, task_id: TaskId, writes: &[(ObjId, Self::Value)]);

    fn store_read(&self, obj: &ObjId) -> Option<Self::Value>;
}

#[verifier::external_trait_specification]
pub trait ExVersionedCommitStore: CommitStore {
    type ExternalTraitSpecificationFor: VersionedCommitStore;

    fn store_read_versioned(&self, obj: &ObjId) -> (Option<Self::Value>, SeqNum);

    fn store_version(&mut self, obj: &ObjId) -> SeqNum;

    fn store_write_advance(&mut self, task_id: TaskId, obj: &ObjId, value: Self::Value);

    fn store_clear_versions(&mut self);

    fn store_merge(&mut self, overlay: &mut Self);
}

/// Runtime store owned by the framework. Tasks borrow an access-checked
/// `TaskStore` facade; backend aliases must obey the no-bypass contract.
#[verifier::reject_recursive_types(S)]
#[verifier::reject_recursive_types(Mode)]
pub struct StoreHandle<S, Mode> {
    inner: S,
    _mode: std::marker::PhantomData<Mode>,
}

impl<S: CommitStore> StoreHandle<S, ReadWrite> {
    /// Stable handle identity; this does not describe mutable store contents.
    pub uninterp spec fn id(&self) -> int;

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
    /// Duplicated keys have no stored-value guarantee.
    #[verifier::external_body]
    pub(crate) fn apply(
        &self,
        task_id: TaskId,
        writes: &Vec<(ObjId, S::Value)>,
        permits: Tracked<&PermitList>,
    ) -> (witness: Tracked<StoreWitness<S::Value>>)
        requires
            permits@.wf(),
            write_data_objs(writes@).subset_of(permits@.objs()),
        ensures
            witness@.matches(self.id(), task_id, writes@),
            witness@.input_permits() == *permits@,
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

/// Apply an ordered write sequence; the last write to an object wins.
pub open spec fn apply_writes<V>(values: IMap<ObjId, V>, writes: Seq<(ObjId, V)>) -> IMap<ObjId, V>
    decreases writes.len(),
{
    if writes.len() == 0 {
        values
    } else {
        let last = writes[writes.len() - 1];
        apply_writes(values, writes.drop_last()).insert(last.0, last.1)
    }
}

/// Trusted storage operations for optimistic epochs, with the same scope as `read` and `apply`.
/// Mutation needs exclusive ownership of the handle, so its views change only through `&mut`.
impl<S: VersionedCommitStore> StoreHandle<S, Versioned> {
    pub uninterp spec fn versions(&self) -> IMap<ObjId, SeqNum>;

    pub uninterp spec fn values(&self) -> IMap<ObjId, S::Value>;

    /// Take ownership of the store and clear its versions for the first epoch.
    #[verifier::external_body]
    pub fn new_versioned(store: S) -> (h: Self)
        ensures
            h.versions() == IMap::<ObjId, SeqNum>::empty(),
    {
        let mut store = store;
        store.store_clear_versions();
        StoreHandle { inner: store, _mode: std::marker::PhantomData }
    }

    #[verifier::external_body]
    pub fn read(&self, object: &ObjId) -> (out: (Option<S::Value>, SeqNum))
        ensures
            out.0 == self.values().get(*object),
            out.1 == head_version(self.versions(), *object),
    {
        self.inner.store_read_versioned(object)
    }

    /// Exclusive access lets storage skip locks while the coordinator validates.
    #[verifier::external_body]
    pub fn version(&mut self, object: &ObjId) -> (out: SeqNum)
        ensures
            out == head_version(self.versions(), *object),
            self.versions() == old(self).versions(),
            self.values() == old(self).values(),
    {
        self.inner.store_version(object)
    }

    #[verifier::external_body]
    pub(crate) fn write(&mut self, task_id: TaskId, object: ObjId, value: S::Value)
        ensures
            self.values() == old(self).values().insert(object, value),
            self.versions() == old(self).versions(),
    {
        self.inner.store_apply(task_id, &[(object, value)])
    }

    #[verifier::external_body]
    pub(crate) fn write_advance(&mut self, task_id: TaskId, object: ObjId, value: S::Value)
        requires
            head_version(old(self).versions(), object).can_advance(),
        ensures
            self.values() == old(self).values().insert(object, value),
            self.versions() == old(self).versions().insert(
                object,
                head_version(old(self).versions(), object).next_spec(),
            ),
    {
        self.inner.store_write_advance(task_id, &object, value)
    }

    /// Prepare storage returned by `run_epoch` for the next epoch.
    #[verifier::external_body]
    pub fn clear_versions(&mut self)
        ensures
            self.values() == old(self).values(),
            self.versions() == IMap::<ObjId, SeqNum>::empty(),
    {
        self.inner.store_clear_versions()
    }

    /// Values seen through `overlay`: objects it advanced, then this store.
    pub open spec fn layered_values(&self, overlay: Self) -> IMap<ObjId, S::Value> {
        self.values().union_prefer_right(overlay.values().restrict(overlay.versions().dom()))
    }

    /// Move the objects `overlay` advanced into this store; `overlay` keeps no versions.
    #[verifier::external_body]
    pub(crate) fn merge(&mut self, overlay: &mut Self)
        ensures
            self.values() == old(self).layered_values(*old(overlay)),
            self.versions() == old(self).versions().union_prefer_right(old(overlay).versions()),
            overlay.versions() == IMap::<ObjId, SeqNum>::empty(),
    {
        self.inner.store_merge(&mut overlay.inner)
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
pub open spec fn write_data_objs<V>(writes: Seq<(ObjId, V)>) -> ISet<ObjId> {
    ISet::new(|obj: ObjId| exists|i: int| 0 <= i < writes.len() && #[trigger] writes[i].0 == obj)
}

} // verus!
