//! Store handles for exec-level `commit_effects` and versioned optimistic epochs.
use std::vec::Vec;

use super::permissions::{lemma_permit_value, PermitList};
use super::spec::task::apply_writes;
use super::spec::versions::head_version;
use super::types::{AuthorityId, ObjId, SeqNum, TaskId};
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

/// Trusted ownership of one stored object, carried by the permit chain that owns it.
///
/// A store mints at most one per object, bound to a fresh authority chain.
/// Only `StoreHandle::apply` changes its value, together with the physical store.
#[verifier::external_body]
pub tracked struct StoreObject {
    _marker: std::marker::PhantomData<()>,
}

impl StoreObject {
    pub uninterp spec fn obj(self) -> ObjId;

    pub uninterp spec fn auth_id(self) -> AuthorityId;

    /// The stored value while this token's permit is held; `None` when absent.
    pub uninterp spec fn value<V>(self) -> Option<V>;
}

/// The store whose objects an authority chain owns, fixed when the chain mints its object.
pub uninterp spec fn authority_store(auth_id: AuthorityId) -> int;

/// Unminted objects of one store handle and their contents when the handle was created.
#[verifier::external_body]
#[verifier::reject_recursive_types(V)]
pub tracked struct StoreGenesis<V> {
    _marker: std::marker::PhantomData<V>,
}

impl<V> StoreGenesis<V> {
    pub uninterp spec fn store_id(self) -> int;

    pub uninterp spec fn unminted(self) -> ISet<ObjId>;

    pub uninterp spec fn initial(self) -> IMap<ObjId, V>;

    /// Only `init_obj_invariant` mints, once per fresh authority chain.
    #[verifier::external_body]
    pub(in crate::framework) proof fn mint(
        tracked &mut self,
        obj: ObjId,
        auth_id: AuthorityId,
    ) -> (tracked object: StoreObject)
        requires
            old(self).unminted().contains(obj),
        ensures
            self.store_id() == old(self).store_id(),
            self.initial() == old(self).initial(),
            self.unminted() == old(self).unminted().remove(obj),
            object.obj() == obj,
            object.auth_id() == auth_id,
            object.value::<V>() == self.initial().get(obj),
            authority_store(auth_id) == self.store_id(),
    {
        unimplemented!()
    }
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

    /// Every object starts unminted, with the store's current contents.
    #[verifier::external_body]
    pub fn new(store: S) -> (out: (Self, Tracked<StoreGenesis<S::Value>>))
        ensures
            out.1@.store_id() == out.0.id(),
            out.1@.unminted() == ISet::<ObjId>::full(),
    {
        (StoreHandle { inner: store, _mode: std::marker::PhantomData }, Tracked::assume_new())
    }

    /// Objects held by these permits belong to this store.
    pub open spec fn owns(&self, permits: PermitList) -> bool {
        forall|i: int|
            #![trigger permits.view()[i]]
            0 <= i < permits.view().len() ==> authority_store(permits.view()[i].object.auth_id())
                == self.id()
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
    ///
    /// Faithful storage: the permits' objects take the values left by these writes.
    #[verifier::external_body]
    pub(crate) fn apply(
        &self,
        task_id: TaskId,
        writes: &Vec<(ObjId, S::Value)>,
        permits: &mut PermitList,
    ) -> (witness: Tracked<StoreWitness<S::Value>>)
        requires
            old(permits).wf(),
            self.owns(*old(permits)),
            write_data_objs(writes@).subset_of(old(permits).objs()),
        ensures
            witness@.matches(self.id(), task_id, writes@),
            witness@.input_permits() == *old(permits),
            permits.same_except_values(*old(permits)),
            permits.values::<S::Value>() == apply_writes(
                old(permits).values::<S::Value>(),
                writes@,
            ),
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

    /// Faithful storage: the store holds the owned object's value.
    #[verifier::external_body]
    pub(crate) fn read_owned(&self, obj: &ObjId, Tracked(object): Tracked<&StoreObject>) -> (result:
        Option<S::Value>)
        requires
            object.obj() == *obj,
            authority_store(object.auth_id()) == self.id(),
        ensures
            result == object.value::<S::Value>(),
    {
        self.inner.store_read(obj)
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
}

/// Trusted failure shell: a rejected task panics before reading or committing.
#[verifier::external_body]
pub(crate) fn reject_access() -> ! {
    panic!("access outside declared access set")
}

/// Borrowed task facade. Every read checks the declared access set.
/// It holds the task's permits, so each read returns the value its permit owns.
#[verifier::reject_recursive_types(S)]
pub struct TaskStore<'a, S: CommitStore> {
    store: &'a StoreHandle<S, ReadWrite>,
    access: &'a Vec<(ObjId, SeqNum)>,
    permits: PermitList,
}

impl<'a, S: CommitStore> TaskStore<'a, S> {
    #[verifier::type_invariant]
    closed spec fn wf(&self) -> bool {
        &&& self.permits.wf()
        &&& self.store.owns(self.permits)
        &&& self.permits.view().len() == self.access.len()
        &&& forall|i: int|
            #![trigger self.permits.view()[i]]
            0 <= i < self.access.len() ==> self.permits.view()[i].obj == self.access@[i].0
    }

    /// Values of the declared objects; absent objects have no entry.
    pub closed spec fn inputs(&self) -> IMap<ObjId, S::Value> {
        self.permits.values::<S::Value>()
    }

    pub closed spec fn permits(&self) -> PermitList {
        self.permits
    }

    pub(crate) fn new(
        store: &'a StoreHandle<S, ReadWrite>,
        access: &'a Vec<(ObjId, SeqNum)>,
        permits: PermitList,
    ) -> (view: Self)
        requires
            permits.wf(),
            store.owns(permits),
            permits.view().len() == access.len(),
            forall|i: int|
                #![trigger permits.view()[i]]
                0 <= i < access.len() ==> permits.view()[i].obj == access@[i].0,
        ensures
            view.permits() == permits,
    {
        Self { store, access, permits }
    }

    pub(crate) fn into_permits(self) -> (permits: PermitList)
        ensures
            permits == self.permits(),
    {
        let TaskStore { permits, .. } = self;
        permits
    }

    pub fn read(&self, obj: &ObjId) -> (value: Option<S::Value>)
        ensures
            value == self.inputs().get(*obj),
    {
        let mut i = 0;
        while i < self.access.len()
            invariant
                i <= self.access.len(),
                forall|j: int| 0 <= j < i ==> #[trigger] self.access@[j].0 != *obj,
            decreases self.access.len() - i,
        {
            if self.access[i].0.id == obj.id {
                proof {
                    use_type_invariant(self);
                    lemma_permit_value::<S::Value>(self.permits.view(), i as int);
                }
                let tracked permit = self.permits.permits.borrow().tracked_borrow(i as int);
                return self.store.read_owned(obj, Tracked(&permit.object));
            }
            i += 1;
        }
        reject_access()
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
