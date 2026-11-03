//! Store handles for exec-level `commit_effects` and optimistic epochs.
use std::vec::Vec;

use super::permissions::{Permit, PermitList};
use super::spec::task::TaskSemantics;
use super::types::{AuthorityId, ObjId, SeqNum, TaskId};
use vstd::imap::IMap;
use vstd::iset::ISet;
use vstd::prelude::*;
use vstd::seq::Seq;

pub use super::commit_store::{CommitStore, OptimisticCommitStore};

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

/// Typestate marker for optimistic epochs: callers read or clear; only the runtime writes values.
pub struct Optimistic;

#[verifier::external_trait_specification]
pub trait ExCommitStore: Send + Sync {
    type ExternalTraitSpecificationFor: CommitStore;

    type Value: Send;

    fn store_apply(&self, task_id: TaskId, writes: &[(ObjId, Self::Value)]);

    fn store_read(&self, obj: &ObjId) -> Option<Self::Value>;
}

#[verifier::external_trait_specification]
pub trait ExOptimisticCommitStore: CommitStore {
    type ExternalTraitSpecificationFor: OptimisticCommitStore;

    fn store_contains(&mut self, obj: &ObjId) -> bool;

    fn store_write(&mut self, task_id: TaskId, obj: &ObjId, value: Self::Value);

    fn store_clear(&mut self);

    fn store_merge(&mut self, epoch_local_committed: &mut Self);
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

    /// The value an object holds at a version of its authority; `None` when absent.
    /// The authority separates runs on one store, whose versions restart.
    pub uninterp spec fn value_at(
        &self,
        auth_id: AuthorityId,
        obj: ObjId,
        version: SeqNum,
    ) -> Option<S::Value>;

    /// Values at the given versions; objects without a version or value are absent.
    pub open spec fn values_at(
        &self,
        auth_ids: IMap<ObjId, AuthorityId>,
        versions: IMap<ObjId, SeqNum>,
    ) -> IMap<ObjId, S::Value> {
        IMap::new(
            |obj: ObjId|
                versions.contains_key(obj) && self.value_at(
                    auth_ids[obj],
                    obj,
                    versions[obj],
                ) is Some,
            |obj: ObjId| self.value_at(auth_ids[obj], obj, versions[obj])->Some_0,
        )
    }

    /// Trusted runtime read call, without a value contract.
    #[verifier::external_body]
    pub fn read(&self, obj: &ObjId) -> (result: Option<S::Value>) {
        self.inner.store_read(obj)
    }

    /// Trusted read under a held permit.
    /// The exclusive permit fixes the version, so the value cannot change while it is held.
    #[verifier::external_body]
    pub fn read_held(&self, obj: &ObjId, Tracked(permit): Tracked<&Permit>) -> (result: Option<
        S::Value,
    >)
        requires
            permit.obj == *obj,
        ensures
            result == self.value_at(permit.auth_id, *obj, permit.version()),
    {
        self.inner.store_read(obj)
    }
}

/// Optimistic storage operations; the `external_body` ones are trusted like `read` and `apply`.
/// Mutation needs exclusive ownership of the handle, so its values change only through `&mut`.
impl<S: OptimisticCommitStore> StoreHandle<S, Optimistic> {
    pub uninterp spec fn values(&self) -> IMap<ObjId, S::Value>;

    /// Wrap a store; its values stay unspecified until `clear` empties it.
    pub fn new_optimistic(store: S) -> (h: Self) {
        StoreHandle { inner: store, _mode: std::marker::PhantomData }
    }

    #[verifier::external_body]
    pub fn read(&self, object: &ObjId) -> (out: Option<S::Value>)
        ensures
            out == self.values().get(*object),
    {
        self.inner.store_read(object)
    }

    /// Exclusive access lets storage skip locks while the validator checks reads.
    #[verifier::external_body]
    pub fn contains(&mut self, object: &ObjId) -> (out: bool)
        ensures
            out == old(self).values().contains_key(*object),
            self.values() == old(self).values(),
    {
        self.inner.store_contains(object)
    }

    #[verifier::external_body]
    pub(crate) fn write(&mut self, task_id: TaskId, object: ObjId, value: S::Value)
        ensures
            self.values() == old(self).values().insert(object, value),
    {
        self.inner.store_write(task_id, &object, value)
    }

    /// Remove every object, for example from an epoch-local committed store after a failed epoch.
    #[verifier::external_body]
    pub fn clear(&mut self)
        ensures
            self.values() == IMap::<ObjId, S::Value>::empty(),
    {
        self.inner.store_clear()
    }

    /// Values seen through `epoch_local_committed`: its objects, then this store.
    pub open spec fn layered_values(&self, epoch_local_committed: Self) -> IMap<ObjId, S::Value> {
        self.values().union_prefer_right(epoch_local_committed.values())
    }

    /// Move every object of `epoch_local_committed` into this store and leave it empty.
    #[verifier::external_body]
    pub(crate) fn merge(&mut self, epoch_local_committed: &mut Self)
        ensures
            self.values() == old(self).layered_values(*old(epoch_local_committed)),
            epoch_local_committed.values() == IMap::<ObjId, S::Value>::empty(),
    {
        self.inner.store_merge(&mut epoch_local_committed.inner)
    }
}

/// Trusted failure shell: a rejected task panics before reading or committing.
#[verifier::external_body]
pub(crate) fn reject_access() -> ! {
    panic!("access outside declared access set")
}

/// Borrowed task facade. Every read checks the declared access set.
/// Reads use the task's held permits, so their values are the task's inputs.
#[verifier::reject_recursive_types(S)]
pub struct TaskStore<'a, S: CommitStore> {
    store: &'a StoreHandle<S, ReadWrite>,
    access: &'a Vec<(ObjId, SeqNum)>,
    permits: Tracked<&'a Seq<Permit>>,
    auth_ids: Ghost<IMap<ObjId, AuthorityId>>,
    versions: Ghost<IMap<ObjId, SeqNum>>,
}

impl<'a, S: CommitStore> TaskStore<'a, S> {
    #[verifier::type_invariant]
    spec fn wf(&self) -> bool {
        held_permits(*self.permits@, self.access@, self.auth_ids@, self.versions@)
    }

    /// The values this task may read: each declared object at its held version.
    pub closed spec fn inputs(&self) -> IMap<ObjId, S::Value> {
        self.store.values_at(self.auth_ids@, self.versions@)
    }

    pub(crate) fn new(
        store: &'a StoreHandle<S, ReadWrite>,
        access: &'a Vec<(ObjId, SeqNum)>,
        permits: Tracked<&'a Seq<Permit>>,
        auth_ids: Ghost<IMap<ObjId, AuthorityId>>,
        versions: Ghost<IMap<ObjId, SeqNum>>,
    ) -> (view: Self)
        requires
            held_permits(*permits@, access@, auth_ids@, versions@),
        ensures
            view.inputs() == store.values_at(auth_ids@, versions@),
    {
        Self { store, access, permits, auth_ids, versions }
    }

    pub fn read(&self, obj: &ObjId) -> (result: Option<S::Value>)
        ensures
            result == self.inputs().get(*obj),
    {
        proof {
            use_type_invariant(self);
        }
        match access_index(self.access, obj) {
            Some(i) => self.store.read_held(
                obj,
                Tracked(self.permits.borrow().tracked_borrow(i as int)),
            ),
            None => reject_access(),
        }
    }
}

/// Each declared object has a permit at its declared version from its recorded authority.
pub open spec fn held_permits(
    permits: Seq<Permit>,
    access: Seq<(ObjId, SeqNum)>,
    auth_ids: IMap<ObjId, AuthorityId>,
    versions: IMap<ObjId, SeqNum>,
) -> bool {
    &&& permits.len() == access.len()
    &&& forall|i: int|
        #![trigger access[i]]
        0 <= i < access.len() ==> {
            &&& permits[i].obj == access[i].0
            &&& permits[i].version() == access[i].1
            &&& auth_ids.contains_key(access[i].0)
            &&& auth_ids[access[i].0] == permits[i].auth_id
            &&& versions.contains_key(access[i].0)
            &&& versions[access[i].0] == access[i].1
        }
}

/// The body returns its specification applied to `TaskStore::inputs()`, the values of its declared objects.
/// Verus checks this for verified bodies; for unverified bodies it is the deterministic-task assumption.
pub open spec fn deterministic_body<
    S: CommitStore,
    T,
    F: FnOnce(&TaskStore<S>) -> (T, Vec<(ObjId, S::Value)>),
>(body: F, task: TaskSemantics<S::Value, T>) -> bool {
    forall|view: &TaskStore<S>, out: (T, Vec<(ObjId, S::Value)>)| #[trigger]
        body.ensures((view,), out) ==> {
            &&& task(view.inputs()).result == out.0
            &&& task(view.inputs()).writes == out.1@
        }
}

fn access_index(access: &Vec<(ObjId, SeqNum)>, obj: &ObjId) -> (index: Option<usize>)
    ensures
        match index {
            Some(i) => i < access.len() && access@[i as int].0 == *obj,
            None => !write_data_objs(access@).contains(*obj),
        },
{
    // Binary search finds `obj` when `access` is sorted by id; otherwise scan.
    let (mut lo, mut hi) = (0, access.len());
    while lo < hi
        invariant
            lo <= hi <= access.len(),
        decreases hi - lo,
    {
        let mid = lo + (hi - lo) / 2;
        if access[mid].0.id == obj.id {
            return Some(mid);
        } else if access[mid].0.id < obj.id {
            lo = mid + 1;
        } else {
            hi = mid;
        }
    }
    let mut i = 0;
    while i < access.len()
        invariant
            i <= access.len(),
            forall|j: int| 0 <= j < i ==> #[trigger] access@[j].0 != *obj,
        decreases access.len() - i,
    {
        if access[i].0.id == obj.id {
            return Some(i);
        }
        i += 1;
    }
    None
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
        if access_index(access, &writes[i].0).is_none() {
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
