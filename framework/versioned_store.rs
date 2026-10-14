#![verifier::deprecated_postcondition_mut_ref_style(true)]
//! Storage contracts for versioned reads and commits in a single-coordinator epoch.
//! Concrete storage behavior is trusted, as it is for `StoreHandle::read` and `apply`.
use super::permissions::PermitList;
use super::spec::versions::{advance_head, head_version};
use super::store::{write_data_objs, StoreHandle, StoreWitness, Versioned, VersionedCommitStore};
use super::types::*;
use vstd::prelude::*;

verus! {

#[verifier::external_trait_specification]
pub trait ExVersionedCommitStore: super::store::CommitStore {
    type ExternalTraitSpecificationFor: VersionedCommitStore;

    fn reset_versions(&mut self);

    fn read_versioned(&self, obj: &ObjId) -> (Option<Self::Value>, u64);

    fn version(&self, obj: &ObjId) -> u64;

    fn commit_versioned(&self, task_id: u64, writes: &[(ObjId, Self::Value)], access: &[ObjId]);
}

/// Exclusive ghost state connecting storage versions to the coordinator's object permits.
/// Only initialization and versioned application construct or change it.
pub tracked struct StoreVersions {
    ghost store_id: int,
    ghost versions: IMap<ObjId, SeqNum>,
}

impl StoreVersions {
    pub closed spec fn store_id(self) -> int {
        self.store_id
    }
}

impl View for StoreVersions {
    type V = IMap<ObjId, SeqNum>;

    closed spec fn view(&self) -> Self::V {
        self.versions
    }
}

/// One storage read. Private fields prevent callers from replacing its object or version.
pub struct ReadObservation {
    object: ObjId,
    version: SeqNum,
    store_id: Ghost<int>,
}

impl ReadObservation {
    pub closed spec fn object(&self) -> ObjId {
        self.object
    }

    pub closed spec fn version(&self) -> SeqNum {
        self.version
    }

    pub closed spec fn store_id(&self) -> int {
        self.store_id@
    }

    pub fn key(&self) -> (object: ObjId)
        ensures
            object == self.object(),
    {
        self.object
    }

    pub fn matches(&self, current: u64) -> (valid: bool)
        ensures
            valid == (self.version().value == current),
    {
        self.version.value == current
    }
}

impl<S: VersionedCommitStore> StoreHandle<S, Versioned> {
    /// Reset epoch-local versions without changing values or allocating runtime metadata.
    #[verifier::external_body]
    pub fn new_versioned(mut store: S) -> (out: (Self, Tracked<StoreVersions>))
        ensures
            out.1@.store_id() == out.0.id(),
            out.1@@ == IMap::<ObjId, SeqNum>::empty(),
    {
        store.reset_versions();
        let handle = Self { inner: store, _mode: std::marker::PhantomData };
        (handle, Tracked::assume_new())
    }

    /// The storage implementation supplies the value and version from the same read.
    #[verifier::external_body]
    pub fn observe(&self, object: ObjId) -> (out: (Option<S::Value>, ReadObservation))
        ensures
            out.1.object() == object,
            out.1.store_id() == self.id(),
    {
        let (value, version) = self.inner.read_versioned(&object);
        (
            value,
            ReadObservation {
                object,
                version: SeqNum { value: version },
                store_id: Ghost(self.id()),
            },
        )
    }

    /// Faithful storage makes this concrete version agree with the exclusive ghost state.
    #[verifier::external_body]
    pub fn version(&self, object: ObjId, versions: Tracked<&StoreVersions>) -> (version: u64)
        requires
            versions@.store_id() == self.id(),
        ensures
            version == head_version(versions@@, object).value,
    {
        self.inner.version(&object)
    }

    /// Apply writes and advance the storage versions using the exact input permits.
    #[verifier::external_body]
    pub(crate) fn apply_versioned(
        &self,
        task_id: u64,
        writes: &Vec<(ObjId, S::Value)>,
        access: &Vec<ObjId>,
        permits: Tracked<&PermitList>,
        Tracked(versions): Tracked<&mut StoreVersions>,
    ) -> (witness: Tracked<StoreWitness<S::Value>>)
        requires
            old(versions).store_id() == self.id(),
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
        self.inner.commit_versioned(task_id, writes.as_slice(), access.as_slice());
        Tracked::assume_new()
    }
}

} // verus!
