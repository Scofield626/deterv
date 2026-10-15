//! Storage handles and application evidence for ordinary and versioned commits.
use std::vec::Vec;

use super::permissions::PermitList;
use super::spec::versions::{advance_head, head_version};
use super::types::{ObjId, SeqNum, MAX_VERSION};
use super::versioned_store::{ReadObservation, StoreVersions};
use vstd::imap::IMap;
use vstd::iset::ISet;
use vstd::prelude::*;
use vstd::seq::Seq;

pub use super::commit_store::CommitStore;
pub use super::versioned_store::VersionedCommitStore;
use vstd::resource::ghost_var::GhostVarAuth;
use vstd::resource::Loc;

verus! {

/// Application evidence for one task's exact writes and input permits.
/// Ordinary storage supplies this evidence through its trusted apply boundary.
/// Versioned storage constructs it from the verified implementation's postcondition.
#[verifier::reject_recursive_types(V)]
pub tracked struct StoreWitness<V> {
    ghost store_id: Loc,
    ghost task_id: u64,
    ghost writes: Seq<(ObjId, V)>,
    ghost input_permits: PermitList,
    ghost store_map: IMap<ObjId, V>,
}

impl<V> StoreWitness<V> {
    pub closed spec fn store_id(self) -> Loc {
        self.store_id
    }

    pub closed spec fn task_id(self) -> u64 {
        self.task_id
    }

    /// Exact ordered writes, including duplicate keys and empty batches.
    pub closed spec fn writes(self) -> Seq<(ObjId, V)> {
        self.writes
    }

    /// A historical snapshot, not ownership of these permits.
    pub closed spec fn input_permits(self) -> PermitList {
        self.input_permits
    }

    pub open spec fn matches(self, store_id: Loc, task_id: u64, writes: Seq<(ObjId, V)>) -> bool {
        &&& self.store_id() == store_id
        &&& self.task_id() == task_id
        &&& self.writes() == writes
    }

    /// The store contents this witness attests to.
    pub closed spec fn store_map(self) -> IMap<ObjId, V> {
        self.store_map
    }
}

/// Typestate marker: the framework holds this — full access including `apply`.
pub struct ReadWrite;

/// Versioned epochs apply writes only through the versioned commit boundary.
pub struct Versioned;

#[verifier::external_trait_specification]
pub trait ExCommitStore: Send + Sync {
    type ExternalTraitSpecificationFor: CommitStore;

    type Value: Send;

    fn store_apply(&self, task_id: u64, writes: &[(ObjId, Self::Value)]);

    fn store_read(&self, obj: &ObjId) -> Option<Self::Value>;
}

/// Storage and a stable ghost identity, shared by both commit interfaces.
/// Versioned mutation requires exclusive access to this handle.
#[verifier::reject_recursive_types(S)]
#[verifier::reject_recursive_types(Mode)]
pub struct StoreHandle<S, Mode> {
    pub(super) identity: Tracked<GhostVarAuth<()>>,
    pub(super) inner: S,
    pub(super) _mode: std::marker::PhantomData<Mode>,
}

impl<S, Mode> StoreHandle<S, Mode> {
    pub closed spec fn id(&self) -> Loc {
        self.identity@.id()
    }
}

impl<S: CommitStore> StoreHandle<S, ReadWrite> {
    /// Trusted runtime read call.
    #[verifier::external_body]
    pub fn read(&self, obj: &ObjId) -> (result: Option<S::Value>) {
        self.inner.store_read(obj)
    }

    pub fn new(store: S) -> (h: Self) {
        let tracked (identity, _) = GhostVarAuth::new(());
        StoreHandle { inner: store, identity: Tracked(identity), _mode: std::marker::PhantomData }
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
        task_id: u64,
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

impl<S: VersionedCommitStore> StoreHandle<S, Versioned> {
    pub closed spec fn versions(&self) -> IMap<ObjId, SeqNum> {
        self.inner.versions()
    }

    pub fn new_versioned(mut store: S) -> (out: (Self, Tracked<StoreVersions>))
        ensures
            out.1@.store_id() == out.0.id(),
            out.1@@ == IMap::<ObjId, SeqNum>::empty(),
            out.0.versions() == out.1@@,
    {
        store.reset_versions();
        let tracked (identity, _) = GhostVarAuth::new(());
        let handle = Self {
            inner: store,
            identity: Tracked(identity),
            _mode: std::marker::PhantomData,
        };
        let tracked versions = StoreVersions::new(handle.id(), handle.versions());
        (handle, Tracked(versions))
    }

    pub fn read(&self, object: &ObjId) -> (value: Option<S::Value>) {
        self.inner.read_versioned(object).0
    }

    pub fn observe(&self, object: ObjId) -> (out: (Option<S::Value>, ReadObservation))
        ensures
            out.1.object() == object,
            out.1.store_id() == self.id(),
            out.1.version() == head_version(self.versions(), object),
    {
        let (value, version) = self.inner.read_versioned(&object);
        (value, ReadObservation::new(object, version, Ghost(self.id())))
    }

    pub fn version(&self, object: ObjId, versions: Tracked<&StoreVersions>) -> (version: u64)
        requires
            versions@.store_id() == self.id(),
            versions@@ == self.versions(),
        ensures
            version == head_version(versions@@, object).value,
    {
        self.inner.version(&object)
    }

    pub(crate) fn apply_versioned(
        &mut self,
        task_id: u64,
        writes: &Vec<(ObjId, S::Value)>,
        access: &Vec<ObjId>,
        permits: Tracked<&PermitList>,
        Tracked(versions): Tracked<&mut StoreVersions>,
    ) -> (witness: Tracked<StoreWitness<S::Value>>)
        requires
            old(versions).store_id() == old(self).id(),
            old(versions)@ == old(self).versions(),
            permits@.wf(),
            permits@.no_overflow(),
            write_data_objs(writes@).subset_of(permits@.objs()),
            access@.no_duplicates(),
            access@.to_set().to_iset() == permits@.objs(),
            permits@.versions() == IMap::new(
                |obj: ObjId| permits@.objs().contains(obj),
                |obj: ObjId| head_version(old(versions)@, obj),
            ),
        ensures
            self.id() == old(self).id(),
            self.versions() == versions@,
            versions.store_id() == old(versions).store_id(),
            versions@ == advance_head(old(versions)@, permits@.objs()),
            witness@.matches(self.id(), task_id, writes@),
            witness@.input_permits() == *permits@,
            forall|i: int|
                #![trigger writes@[i]]
                0 <= i < writes.len() && (forall|j: int|
                    0 <= j < writes.len() && #[trigger] writes@[j].0 == writes@[i].0 ==> j == i)
                    ==> witness@.store_map().contains_key(writes@[i].0)
                    && witness@.store_map()[writes@[i].0] == writes@[i].1,
    {
        proof {
            super::permissions::lemma_permit_versions_no_overflow(permits@.view());
        }
        assert forall|o: ObjId| #[trigger] access@.contains(o) implies head_version(
            self.versions(),
            o,
        ).value < MAX_VERSION by {
            assert(permits@.objs().contains(o));
            assert(permits@.versions().contains_key(o));
            assert(permits@.versions()[o].can_advance());
        }
        self.inner.commit_versioned(task_id, writes, access);
        proof {
            versions.set_versions(self.inner.versions());
        }
        Tracked(
            StoreWitness {
                store_id: self.id(),
                task_id,
                writes: writes@,
                input_permits: *permits@,
                store_map: self.inner.values(),
            },
        )
    }
}

} // verus!
