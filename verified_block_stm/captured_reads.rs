#![verifier::deprecated_postcondition_mut_ref_style(true)]
//! A transaction attempt retains the first value and origin returned for each key.
use super::reads::{read, Entry, Origin, Read};
use std::collections::BTreeMap;
use std::sync::Arc;
use vstd::prelude::*;

verus! {

pub struct Captured<V> {
    pub origin: Origin,
    pub value: Option<Arc<V>>,
}

impl<V> Captured<V> {
    fn copy(&self) -> (result: Self)
        ensures
            result == *self,
    {
        let value = match &self.value {
            Some(value) => Some(Arc::clone(value)),
            None => None,
        };
        Captured { origin: self.origin, value }
    }

    pub open spec fn agrees(self, observed: Read<Arc<V>>) -> bool {
        match observed {
            Read::Dependency(_) => false,
            Read::Value { origin, value } => self.origin == origin && match value {
                Some(value) => self.value == Some(*value),
                None => self.value is None,
            },
        }
    }
}

pub struct CapturedReads<V> {
    reader: u32,
    entries: BTreeMap<u64, Captured<V>>,
}

impl<V> CapturedReads<V> {
    pub closed spec fn reader(self) -> u32 {
        self.reader
    }

    pub closed spec fn entries(self) -> Map<u64, Captured<V>> {
        self.entries@
    }

    pub fn new(reader: u32) -> (result: Self)
        ensures
            result.reader() == reader,
            result.entries().is_empty(),
    {
        CapturedReads { reader, entries: BTreeMap::new() }
    }

    /// A dependency leaves the cache unchanged; a resumed read must look up the key again.
    /// The caller supplies this key's protected map and captured initial value.
    pub fn get(
        &mut self,
        key: u64,
        writes: &BTreeMap<u32, Entry<Arc<V>>>,
        initial: &Option<Arc<V>>,
    ) -> (result: Result<Captured<V>, u32>)
        ensures
            self.reader() == old(self).reader(),
            match result {
                Ok(captured) => {
                    &&& self.entries() == old(self).entries().insert(key, captured)
                    &&& if old(self).entries().contains_key(key) {
                        captured == old(self).entries()[key]
                    } else {
                        exists|observed: Read<Arc<V>>| #[trigger]
                            captured.agrees(observed) && observed.agrees(
                                writes@,
                                *initial,
                                old(self).reader(),
                            )
                    }
                },
                Err(writer) => {
                    &&& self.entries() == old(self).entries()
                    &&& !old(self).entries().contains_key(key)
                    &&& Read::Dependency(writer).agrees(writes@, *initial, old(self).reader())
                },
            },
    {
        if let Some(captured) = self.entries.get(&key) {
            return Ok(captured.copy());
        }
        let observed = read(writes, initial, self.reader);
        match observed {
            Read::Dependency(writer) => Err(writer),
            Read::Value { origin, value } => {
                let value = match value {
                    Some(value) => Some(Arc::clone(value)),
                    None => None,
                };
                let captured = Captured { origin, value };
                assert(captured.agrees(observed));
                self.entries.insert(key, captured.copy());
                Ok(captured)
            },
        }
    }
}

} // verus!
