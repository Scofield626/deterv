#![verifier::deprecated_postcondition_mut_ref_style(true)]
//! Storage for optimistic epochs: each object has a current value and version.
use super::spec::versions::head_version;
use super::types::*;
use std::collections::HashMap;
use vstd::prelude::*;
use vstd::std_specs::hash::*;

verus! {

broadcast use group_hash_axioms;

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

/// Versioned counterpart of `CommitStore` for `StoreHandle<S, Versioned>`.
/// Mutation needs exclusive ownership, so implementations prove these contracts.
pub trait VersionedCommitStore: Send + Sync {
    type Value: Send;

    spec fn versions(&self) -> IMap<ObjId, SeqNum>;

    spec fn values(&self) -> IMap<ObjId, Self::Value>;

    /// Return the value and version from one entry, including absent objects.
    fn read(&self, object: &ObjId) -> (out: (Option<Self::Value>, u64))
        ensures
            out.0 == self.values().get(*object),
            out.1 == head_version(self.versions(), *object).value,
    ;

    fn version(&self, object: &ObjId) -> (out: u64)
        ensures
            out == head_version(self.versions(), *object).value,
    ;

    fn write(&mut self, object: ObjId, value: Self::Value)
        ensures
            self.values() == old(self).values().insert(object, value),
            self.versions() == old(self).versions(),
    ;

    fn advance(&mut self, object: ObjId)
        requires
            head_version(old(self).versions(), object).can_advance(),
        ensures
            self.values() == old(self).values(),
            self.versions() == old(self).versions().insert(
                object,
                head_version(old(self).versions(), object).next_spec(),
            ),
    ;
}

struct Entry<V: Copy> {
    value: Option<V>,
    // None is the epoch's initial version, including preloaded values.
    version: Option<SeqNum>,
}

/// One map from each object to its current value and version.
/// Copyable values let this implementation prove exact returned values.
pub struct InMemoryVersionedStore<V: Copy + Send + Sync> {
    entries: HashMap<u64, Entry<V>>,
}

impl<V: Copy + Send + Sync> InMemoryVersionedStore<V> {
    pub fn new() -> (out: Self)
        ensures
            out.versions() == IMap::<ObjId, SeqNum>::empty(),
            out.values() == IMap::<ObjId, V>::empty(),
    {
        Self { entries: HashMap::new() }
    }
}

impl<V: Copy + Send + Sync> VersionedCommitStore for InMemoryVersionedStore<V> {
    type Value = V;

    closed spec fn versions(&self) -> IMap<ObjId, SeqNum> {
        IMap::new(
            |o: ObjId| self.entries@.contains_key(o.id) && self.entries@[o.id].version is Some,
            |o: ObjId| self.entries@[o.id].version->Some_0,
        )
    }

    closed spec fn values(&self) -> IMap<ObjId, V> {
        IMap::new(
            |o: ObjId| self.entries@.contains_key(o.id) && self.entries@[o.id].value is Some,
            |o: ObjId| self.entries@[o.id].value->Some_0,
        )
    }

    fn read(&self, object: &ObjId) -> (out: (Option<V>, u64)) {
        match self.entries.get(&object.id) {
            Some(entry) => (
                entry.value,
                match entry.version {
                    Some(v) => v.value,
                    None => INITIAL_VERSION,
                },
            ),
            None => (None, INITIAL_VERSION),
        }
    }

    fn version(&self, object: &ObjId) -> (out: u64) {
        self.read(object).1
    }

    fn write(&mut self, object: ObjId, value: V) {
        let version = match self.entries.get(&object.id) {
            Some(entry) => entry.version,
            None => None,
        };
        self.entries.insert(object.id, Entry { value: Some(value), version });
    }

    fn advance(&mut self, object: ObjId) {
        let (value, version) = self.read(&object);
        self.entries.insert(
            object.id,
            Entry { value, version: Some(SeqNum { value: version + 1 }) },
        );
    }
}

} // verus!
