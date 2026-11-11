//! Store handles for exec-level `commit_effects` and optimistic epochs.
use std::vec::Vec;

use super::permissions::{ObjInvariant, Permit, PermitList};
use super::spec::task::{apply_writes, TaskView};
use super::types::{AuthorityId, ObjId, ObjKey, SeqNum, TaskId, INITIAL_VERSION};
use vstd::imap::IMap;
use vstd::iset::ISet;
use vstd::prelude::*;
use vstd::seq::Seq;

pub use super::commit_store::{CommitStore, OptimisticCommitStore};

verus! {

/// Trusted proof token binding one application to its store, task, writes, and input permits.
///
/// Produced *only* by [`StoreHandle::apply`], so release can check that the physical write ran
/// for the intended store, task, and writes. Its `store_map` describes uniquely keyed writes;
/// the values later reads return come from `apply`'s `holds_writes` postcondition.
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
/// `TaskStore` view; backend aliases must obey the no-bypass contract.
#[verifier::reject_recursive_types(S)]
#[verifier::reject_recursive_types(Mode)]
pub struct StoreHandle<S, Mode> {
    inner: S,
    _mode: std::marker::PhantomData<Mode>,
}

impl<S: CommitStore> StoreHandle<S, ReadWrite> {
    /// Stable identity of the wrapped instance; this does not describe mutable store contents.
    pub uninterp spec fn id(&self) -> int;

    /// Trusted wrap of the instance a run starts on: its bytes are every object's initial value.
    /// A run's authorities are used only at the instances of this store; `instance` and `genesis`
    /// wrap every other one.
    #[verifier::external_body]
    pub fn new(store: S) -> (h: Self)
        ensures
            holds_initial(h.id()),
    {
        StoreHandle { inner: store, _mode: std::marker::PhantomData }
    }

    /// Trusted wrap of another instance of this store, on the same machine or another: it has
    /// this instance's values and holds none of them until `update_with_fetched` writes one.
    #[verifier::external_body]
    pub fn instance(&self, store: S) -> (h: Self)
        ensures
            forall|auth_id: AuthorityId, obj: ObjId, version: SeqNum| #[trigger]
                h.value_at(auth_id, obj, version) == self.value_at(auth_id, obj, version),
    {
        StoreHandle { inner: store, _mode: std::marker::PhantomData }
    }

    /// Trusted wrap of another instance that starts with the bytes of this one, which `new` made:
    /// it has this instance's values and holds the initial version of each object under its
    /// authority in `auth_ids`. The bytes stay equal until that authority first writes the object.
    #[verifier::external_body]
    pub fn genesis(&self, store: S, Ghost(auth_ids): Ghost<IMap<ObjId, AuthorityId>>) -> (h: Self)
        requires
            holds_initial(self.id()),
        ensures
            forall|auth_id: AuthorityId, obj: ObjId, version: SeqNum| #[trigger]
                h.value_at(auth_id, obj, version) == self.value_at(auth_id, obj, version),
            forall|obj: ObjId| #[trigger]
                auth_ids.contains_key(obj) ==> holds(
                    h.id(),
                    (obj, SeqNum { value: INITIAL_VERSION }),
                    auth_ids[obj],
                ),
    {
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
    /// Duplicated keys have no stored-value guarantee in the witness.
    /// Each held object's next version holds the task's last write to it,
    /// or its old value if unwritten; see `holds_writes`.
    /// An unwritten object keeps its bytes, so the store must hold every permit's version.
    /// Two applications at one permit version would contradict that claim, so `apply` is visible
    /// only in `framework`, whose one call, in `commit_effects`, consumes the permits.
    #[verifier::external_body]
    pub(super) fn apply(
        &self,
        task_id: TaskId,
        writes: &Vec<(ObjId, S::Value)>,
        permits: Tracked<&PermitList>,
    ) -> (witness: Tracked<StoreWitness<S::Value>>)
        requires
            permits@.wf(),
            permits@.no_overflow(),
            objs_of(writes@).subset_of(permits@.objs()),
            holds_all(self.id(), permits@.view()),
        ensures
            witness@.matches(self.id(), task_id, writes@),
            witness@.input_permits() == *permits@,
            forall|i: int|
                #![trigger writes@[i]]
                0 <= i < writes.len() && (forall|j: int|
                    0 <= j < writes.len() && #[trigger] writes@[j].0 == writes@[i].0 ==> j == i)
                    ==> witness@.store_map().contains_key(writes@[i].0)
                    && witness@.store_map()[writes@[i].0] == writes@[i].1,
            self.holds_writes(permits@.view(), writes@),
    {
        self.inner.store_apply(task_id, writes.as_slice());
        Tracked::assume_new()
    }

    /// The value an object has at a version of its authority; `None` when absent.
    /// The authority separates runs on one store, whose versions restart.
    /// The instances of a store have the same values; `holds` says whose bytes show one.
    pub uninterp spec fn value_at(
        &self,
        auth_id: AuthorityId,
        obj: ObjId,
        version: SeqNum,
    ) -> Option<S::Value>;

    /// Faithful storage: at each permit's next version, the store holds its object, whose value
    /// is its last write in `writes`, or, if `writes` skips it, its value at the permit's version.
    pub open spec fn holds_writes(
        &self,
        permits: Seq<Permit>,
        writes: Seq<(ObjId, S::Value)>,
    ) -> bool {
        forall|i: int|
            0 <= i < permits.len() ==> {
                let permit = #[trigger] permits[i];
                let next = self.value_at(permit.auth_id, permit.obj, permit.version().next_spec());
                &&& holds(self.id(), (permit.obj, permit.version().next_spec()), permit.auth_id)
                &&& next == if objs_of(writes).contains(permit.obj) {
                    apply_writes(IMap::empty(), writes).get(permit.obj)
                } else {
                    self.value_at(permit.auth_id, permit.obj, permit.version())
                }
            }
    }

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

    /// Trusted read under a held permit, at a store that holds the permit's version.
    /// The exclusive permit fixes the version, so the value cannot change while it is held.
    #[verifier::external_body]
    pub fn read_held(&self, obj: &ObjId, Tracked(permit): Tracked<&Permit>) -> (result: Option<
        S::Value,
    >)
        requires
            permit.wf(),
            permit.obj == *obj,
            holds(self.id(), (*obj, permit.version()), permit.auth_id),
        ensures
            result == self.value_at(permit.auth_id, *obj, permit.version()),
    {
        self.inner.store_read(obj)
    }

    /// Trusted write of a value fetched from another instance, under the object's permit at the
    /// value's version. The authority handle shows that the permit is this object's; the permit's
    /// `obj` field is only a label.
    /// The value is the object's value at that version, so only this instance's bytes change.
    /// No task writes it, so the store sees the one task id that no run allocates.
    #[verifier::external_body]
    pub fn update_with_fetched(
        &self,
        obj: ObjId,
        value: S::Value,
        Tracked(authority): Tracked<&ObjInvariant>,
        Tracked(permit): Tracked<&Permit>,
    )
        requires
            permit.wf(),
            authority.constant() == (obj, permit.auth_id),
            self.value_at(permit.auth_id, obj, permit.version()) == Some(value),
        ensures
            holds(self.id(), (obj, permit.version()), permit.auth_id),
    {
        self.inner.store_apply(TaskId::MAX, &[(obj, value)]);
    }
}

/// The instance with identity `instance_id` has, as its bytes for the slot's object, the object's
/// value at the slot's version of its authority. One authority per object writes a store at a time,
/// and only the holder of its permit at that version writes those bytes, so the fact lasts as long
/// as that permit does.
pub uninterp spec fn holds(instance_id: int, slot: ObjKey, auth_id: AuthorityId) -> bool;

/// The instance holds every object's initial version, for every authority.
pub open spec fn holds_initial(instance_id: int) -> bool {
    forall|auth_id: AuthorityId, obj: ObjId| #[trigger]
        holds(instance_id, (obj, SeqNum { value: INITIAL_VERSION }), auth_id)
}

/// The instance holds each permit's object at the permit's version.
pub open spec fn holds_all(instance_id: int, permits: Seq<Permit>) -> bool {
    forall|i: int|
        0 <= i < permits.len() ==> holds(
            instance_id,
            ((#[trigger] permits[i]).obj, permits[i].version()),
            permits[i].auth_id,
        )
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
    pub open spec fn layered_values(&self, epoch_local_committed: &Self) -> IMap<ObjId, S::Value> {
        self.values().union_prefer_right(epoch_local_committed.values())
    }

    /// Move every object of `epoch_local_committed` into this store and leave it empty.
    #[verifier::external_body]
    pub(crate) fn merge(&mut self, epoch_local_committed: &mut Self)
        ensures
            self.values() == old(self).layered_values(old(epoch_local_committed)),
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

/// The pessimistic runtime's `TaskView`: reads go through the task's held permits.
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
        &&& held_permits(*self.permits@, self.access@, self.auth_ids@, self.versions@)
        &&& holds_all(self.store.id(), *self.permits@)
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
            holds_all(store.id(), *permits@),
        ensures
            view.state() == store.values_at(auth_ids@, versions@),
    {
        Self { store, access, permits, auth_ids, versions }
    }

    /// The declared objects; `get` rejects every other read.
    pub(crate) fn access(&self) -> (access: &Vec<(ObjId, SeqNum)>)
        ensures
            self.reads() == objs_of(access@),
    {
        self.access
    }
}

impl<'a, S: CommitStore> TaskView<S::Value> for TaskStore<'a, S> {
    /// Each declared object at its held version; `get` panics on any other object.
    closed spec fn state(&self) -> IMap<ObjId, S::Value> {
        self.store.values_at(self.auth_ids@, self.versions@)
    }

    /// The declared objects, which include every object read.
    closed spec fn reads(&self) -> ISet<ObjId> {
        objs_of(self.access@)
    }

    fn get(&mut self, object: ObjId) -> (value: Option<S::Value>) {
        proof {
            use_type_invariant(&*self);
        }
        let value = match access_index(self.access, &object) {
            Some(i) => self.store.read_held(
                &object,
                Tracked(self.permits.borrow().tracked_borrow(i as int)),
            ),
            None => reject_access(),
        };
        value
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
            &&& permits[i].wf()
            &&& permits[i].obj == access[i].0
            &&& permits[i].version() == access[i].1
            &&& auth_ids.contains_key(access[i].0)
            &&& auth_ids[access[i].0] == permits[i].auth_id
            &&& versions.contains_key(access[i].0)
            &&& versions[access[i].0] == access[i].1
        }
}

fn access_index(access: &Vec<(ObjId, SeqNum)>, obj: &ObjId) -> (index: Option<usize>)
    ensures
        match index {
            Some(i) => i < access.len() && access@[i as int].0 == *obj,
            None => !objs_of(access@).contains(*obj),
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
        valid ==> objs_of(writes@).subset_of(objs_of(access@)),
{
    let mut i = 0;
    while i < writes.len()
        invariant
            i <= writes.len(),
            forall|j: int| 0 <= j < i ==> objs_of(access@).contains(#[trigger] writes@[j].0),
        decreases writes.len() - i,
    {
        if access_index(access, &writes[i].0).is_none() {
            return false;
        }
        i += 1;
    }
    true
}

/// The objects named in a sequence of (object, data) pairs.
pub open spec fn objs_of<V>(pairs: Seq<(ObjId, V)>) -> ISet<ObjId> {
    ISet::new(|obj: ObjId| exists|i: int| 0 <= i < pairs.len() && #[trigger] pairs[i].0 == obj)
}

} // verus!
