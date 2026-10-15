#![verifier::deprecated_postcondition_mut_ref_style(true)]
//! Single-version storage with verified reads, resets, and access-version updates.
use crate::framework::spec::versions::{advance_head, head_version};
use crate::framework::store::write_data_objs;
use crate::framework::types::*;
use crate::framework::versioned_store::{apply_writes, VersionedCommitStore};
use std::collections::HashMap;
use vstd::prelude::*;
use vstd::std_specs::hash::*;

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
        Self { entries: HashMap::new() }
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
            decreases writes.len() - i,
        {
            let (object, value) = writes[i];
            self.insert(object, value);
            assert(writes@.take(i as int + 1).drop_last() =~= writes@.take(i as int));
            i += 1;
        }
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
            i += 1;
        }
    }
}

} // verus!
