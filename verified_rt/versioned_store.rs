#![verifier::deprecated_postcondition_mut_ref_style(true)]
//! Single-version storage with verified reads, resets, and access-version updates.
use crate::framework::spec::versions::{advance_head, head_version};
use crate::framework::store::write_data_objs;
use crate::framework::types::*;
use crate::framework::versioned_store::{apply_writes, VersionedCommitStore};
use std::collections::HashMap;
use vstd::prelude::*;
use vstd::std_specs::hash::*;
use vstd::std_specs::iter::IteratorSpec;

verus! {

broadcast use {group_hash_axioms, vstd::seq::group_seq_lemmas, vstd::seq_lib::group_seq_properties};

struct Entry<V: Copy> {
    value: Option<V>,
    // None is the epoch's initial version, including preloaded values.
    version: Option<SeqNum>,
}

/// One current value and version per object. Shared reads need no lock.
/// Copyable values let the reference implementation prove exact returned values.
pub struct VersionedStore<V: Copy + Send + Sync> {
    entries: HashMap<u64, Entry<V>>,
}

impl<V: Copy + Send + Sync> VersionedStore<V> {
    pub fn new() -> (out: Self)
        ensures
            out.versions() == IMap::<ObjId, SeqNum>::empty(),
            out.values() == IMap::<ObjId, V>::empty(),
    {
        let out = Self { entries: HashMap::new() };
        assert(out.versions() =~= IMap::<ObjId, SeqNum>::empty());
        assert(out.values() =~= IMap::<ObjId, V>::empty());
        out
    }

    /// Preload or replace a value without changing its version.
    pub fn insert(&mut self, object: ObjId, value: V)
        ensures
            self.versions() == old(self).versions(),
            self.values() == old(self).values().insert(object, value),
    {
        let version = match self.entries.get(&object.id) {
            Some(entry) => entry.version,
            None => None,
        };
        self.entries.insert(object.id, Entry { value: Some(value), version });
        assert(self.versions() =~= old(self).versions());
        assert(self.values() =~= old(self).values().insert(object, value));
    }
}

impl<V: Copy + Send + Sync> VersionedCommitStore for VersionedStore<V> {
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

    fn reset_versions(&mut self) {
        let mut reset: HashMap<u64, Entry<V>> = HashMap::new();
        let entries = self.entries.iter();
        let ghost pairs = entries.remaining();
        for (key, entry) in iter: entries
            invariant
                iter.seq() == pairs,
                pairs.unref().to_set() == self.entries@.kv_pairs(),
                forall|j: int|
                    0 <= j < pairs.len() ==> self.entries@.contains_key(*pairs[j].0)
                        && self.entries@[#[trigger] *pairs[j].0] == *pairs[j].1,
                forall|key: u64| #[trigger]
                    reset@.contains_key(key) ==> reset@[key].version is None,
                forall|key: u64| #[trigger]
                    reset@.contains_key(key) ==> self.entries@.contains_key(key)
                        && reset@[key].value == self.entries@[key].value,
                forall|j: int|
                    0 <= j < iter.index() ==> reset@.contains_key(#[trigger] *pairs[j].0),
        {
            reset.insert(*key, Entry { value: entry.value, version: None });
        }
        let ghost before = self.values();
        assert forall|key: u64| #[trigger]
            self.entries@.contains_key(key) implies reset@.contains_key(key) by {
            let pair = (key, self.entries@[key]);
            assert(self.entries@.kv_pairs().contains(pair));
            let j = choose|j: int|
                0 <= j < pairs.len() && (#[trigger] *pairs[j].0, *pairs[j].1) == pair;
            assert(reset@.contains_key(*pairs[j].0));
        }
        self.entries = reset;
        assert(self.versions() =~= IMap::<ObjId, SeqNum>::empty());
        assert(self.values() =~= before);
    }

    fn read_versioned(&self, object: &ObjId) -> (out: (Option<V>, u64)) {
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
        match self.entries.get(&object.id) {
            Some(entry) => match entry.version {
                Some(v) => v.value,
                None => INITIAL_VERSION,
            },
            None => INITIAL_VERSION,
        }
    }

    fn commit_versioned(&mut self, task_id: u64, writes: &Vec<(ObjId, V)>, access: &Vec<ObjId>) {
        let ghost initial_versions = self.versions();
        let ghost initial_values = self.values();
        let mut i = 0;
        while i < writes.len()
            invariant
                i <= writes.len(),
                self.versions() == initial_versions,
                self.values() == apply_writes(initial_values, writes@.take(i as int)),
                forall|j: int|
                    #![trigger writes@[j]]
                    0 <= j < i && (forall|k: int|
                        j < k < i ==> #[trigger] writes@[k].0 != writes@[j].0)
                        ==> self.values().contains_key(writes@[j].0) && self.values()[writes@[j].0]
                        == writes@[j].1,
            decreases writes.len() - i,
        {
            let (object, value) = writes[i];
            self.insert(object, value);
            assert(writes@.take(i as int + 1).drop_last() =~= writes@.take(i as int));
            i += 1;
        }
        assert(writes@.take(writes.len() as int) == writes@);
        let ghost written = self.values();
        let mut i = 0;
        while i < access.len()
            invariant
                i <= access.len(),
                access@.no_duplicates(),
                self.values() == written,
                self.versions() == advance_head(
                    initial_versions,
                    access@.take(i as int).to_set().to_iset(),
                ),
                forall|o: ObjId| #[trigger]
                    access@.contains(o) ==> head_version(initial_versions, o).value < MAX_VERSION,
            decreases access.len() - i,
        {
            let object = access[i];
            assert(!access@.take(i as int).contains(object));
            assert(!access@.take(i as int).to_set().to_iset().contains(object));
            assert(head_version(self.versions(), object) == head_version(initial_versions, object));
            assert(access@.contains(object));
            let version = self.version(&object);
            let value = match self.entries.get(&object.id) {
                Some(entry) => entry.value,
                None => None,
            };
            let ghost prior = self.versions();
            self.entries.insert(
                object.id,
                Entry { value, version: Some(SeqNum { value: version + 1 }) },
            );
            assert(self.versions() =~= prior.insert(
                object,
                SeqNum { value: (version + 1) as u64 },
            ));
            assert(self.values() =~= written);
            assert(access@.take(i as int + 1) =~= access@.take(i as int).push(object));
            assert(access@.take(i as int + 1).to_set().to_iset() =~= access@.take(
                i as int,
            ).to_set().to_iset().insert(object));
            assert(self.versions() =~= advance_head(
                initial_versions,
                access@.take(i as int + 1).to_set().to_iset(),
            ));
            i += 1;
        }
        assert(access@.take(access.len() as int) == access@);
    }
}

} // verus!
