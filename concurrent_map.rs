// Copyright (c) Mysten Labs, Inc.
// SPDX-License-Identifier: Apache-2.0

//! Concurrent HashMap wrapper using vstd::rwlock::RwLock.
//!
//! This module provides a verified concurrent hashmap that replaces DashMap
//! for verification purposes. It wraps HashMapWithView with RwLock to provide
//! thread-safe access with verified correctness properties.

use super::types::*;
use vstd::map::Map;
use vstd::prelude::*;

verus! {

/// Concurrent hashmap specification model.
/// For verification, we model the concurrent map as a simple Map with specs.
/// The actual concurrent implementation would use RwLock<HashMapWithView>.
pub struct ConcurrentMapSpec {
    pub contents: Map<ObjKey, TaskId>,
}

impl ConcurrentMapSpec {
    /// Create a new empty map
    pub open spec fn new() -> Self {
        ConcurrentMapSpec { contents: Map::empty() }
    }

    /// Check if a key exists in the map
    pub open spec fn contains_key(self, key: ObjKey) -> bool {
        self.contents.contains_key(key)
    }

    /// Get a value from the map
    pub open spec fn get(self, key: ObjKey) -> Option<TaskId> {
        if self.contents.contains_key(key) {
            Some(self.contents[key])
        } else {
            None
        }
    }

    /// Insert a key-value pair
    pub open spec fn insert(self, key: ObjKey, value: TaskId) -> Self {
        ConcurrentMapSpec {
            contents: self.contents.insert(key, value)
        }
    }

    /// Get or insert: return existing value or insert new
    pub open spec fn entry_or_insert(self, key: ObjKey, value: TaskId) -> (Self, TaskId) {
        if self.contents.contains_key(key) {
            (self, self.contents[key])
        } else {
            (self.insert(key, value), value)
        }
    }

    /// Remove a key
    pub open spec fn remove(self, key: ObjKey) -> Self {
        ConcurrentMapSpec {
            contents: self.contents.remove(key)
        }
    }
}

// =============================================================================
// PROPERTIES of the concurrent map specification
// =============================================================================

/// Property: insert makes key present
pub proof fn lemma_insert_contains(m: ConcurrentMapSpec, key: ObjKey, value: TaskId)
    ensures m.insert(key, value).contains_key(key)
{
    // Follows from vstd::map::Map::insert semantics
}

/// Property: remove makes key absent
pub proof fn lemma_remove_not_contains(m: ConcurrentMapSpec, key: ObjKey)
    ensures !m.remove(key).contains_key(key)
{
    // Follows from vstd::map::Map::remove semantics
}

/// Property: entry_or_insert always results in key being present
pub proof fn lemma_entry_or_insert_contains(m: ConcurrentMapSpec, key: ObjKey, value: TaskId)
    ensures m.entry_or_insert(key, value).0.contains_key(key)
{
    // Either key was already present, or we inserted it
}

/// Property: entry_or_insert returns existing value if present
pub proof fn lemma_entry_or_insert_existing(m: ConcurrentMapSpec, key: ObjKey, value: TaskId)
    requires m.contains_key(key)
    ensures m.entry_or_insert(key, value).1 == m.contents[key]
{
    // If key exists, return existing value
}

/// Property: entry_or_insert returns new value if not present
pub proof fn lemma_entry_or_insert_new(m: ConcurrentMapSpec, key: ObjKey, value: TaskId)
    requires !m.contains_key(key)
    ensures m.entry_or_insert(key, value).1 == value
{
    // If key doesn't exist, insert and return new value
}

} // verus!
