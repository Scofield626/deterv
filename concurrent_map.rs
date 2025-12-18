// Copyright (c) Mysten Labs, Inc.
// SPDX-License-Identifier: Apache-2.0

//! Concurrent HashMap wrapper with linearizability specification.
//!
//! This module provides a verified concurrent hashmap specification that models
//! DashMap for verification purposes.
//!
//! # Concurrency Model
//!
//! The specification models concurrent operations with the following properties:
//!
//! ## Linearizability
//! Each operation (insert, get, entry_or_insert) is modeled as an atomic transition.
//! The linearization point for each operation is:
//! - `insert`: The moment the key-value pair is added to the map
//! - `get`: The moment the presence/absence of the key is observed
//! - `entry_or_insert`: The moment the existing value is read or new value is inserted
//!
//! ## Rely-Guarantee Conditions
//! - **Rely**: Other tasks may insert new (key, value) pairs, but existing entries
//!   for a given key are never modified or removed during normal operation.
//! - **Guarantee**: A task only inserts itself into the map for its assigned next_version keys.
//!
//! ## Invariants
//! - Once a key is inserted, its value never changes (immutability of version entries)
//! - Keys are unique by construction (ObjId, SeqNum pairs)

use super::types::*;
use vstd::map::Map;
use vstd::prelude::*;

verus! {

/// Concurrent hashmap specification model with atomic transition semantics.
///
/// For verification, we model the concurrent map as a simple Map with specs.
/// The actual concurrent implementation (DashMap) provides linearizable operations.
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

// =============================================================================
// CONCURRENCY INVARIANTS
// =============================================================================

/// Invariant: Once a key is inserted, its value never changes.
/// This is a key property for the dependency controller's correctness.
pub open spec fn map_invariant_entry_immutable(
    old_map: ConcurrentMapSpec,
    new_map: ConcurrentMapSpec,
    key: ObjKey
) -> bool {
    old_map.contains_key(key) ==> (
        new_map.contains_key(key) &&
        new_map.contents[key] == old_map.contents[key]
    )
}

/// Lemma: entry_or_insert preserves the immutability invariant for all existing keys
pub proof fn lemma_entry_or_insert_preserves_existing(
    m: ConcurrentMapSpec,
    key: ObjKey,
    value: TaskId
)
    ensures
        forall|k: ObjKey| m.contains_key(k) ==> (
            #[trigger] m.entry_or_insert(key, value).0.contains_key(k) &&
            m.entry_or_insert(key, value).0.contents[k] == m.contents[k]
        )
{
    // Insert only affects the inserted key, all other keys are preserved
}

/// Lemma: Monotonicity - keys are never removed during normal operation
pub proof fn lemma_entry_or_insert_monotonic(
    m: ConcurrentMapSpec,
    key: ObjKey,
    value: TaskId
)
    ensures
        forall|k: ObjKey| #[trigger] m.contains_key(k) ==>
            m.entry_or_insert(key, value).0.contains_key(k)
{
    // entry_or_insert only adds keys, never removes
}

} // verus!
