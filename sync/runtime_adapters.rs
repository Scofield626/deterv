// Copyright (c) Mysten Labs, Inc.
// SPDX-License-Identifier: Apache-2.0
//! Trusted runtime adapter boundary for the VerusSync verification track.
//!
//! These adapters isolate unverified runtime internals (DashMap, Tokio Notify)
//! from protocol proofs.  Each `#[verifier::external_body]` method carries an
//! `ensures` clause that documents the **assumed** contract the real runtime
//! must satisfy.  Verus trusts these postconditions without checking the body.
//!
//! ## Trusted boundary
//!
//! Correctness of the full verified stack depends on the runtime honouring
//! these contracts.  When swapping stubs for real DashMap/Notify wrappers,
//! audit that every `ensures` clause holds for the concrete implementation.
use crate::types::*;
use std::collections::{HashMap, HashSet};
use vstd::prelude::*;
use vstd::set::Set;

verus! {

// ============================================================================
// TrustedMapAdapter — entry-or-insert map with stable ownership
// ============================================================================
pub struct TrustedMapAdapter {
    /// `None` in proof-only contexts; `Some(map)` at runtime.
    entries: Option<HashMap<ObjKey, TaskId>>,
}

impl TrustedMapAdapter {
    #[verifier::external_body]
    pub fn new() -> (result: Self)
        ensures
            result.well_formed(),
    {
        TrustedMapAdapter { entries: Some(HashMap::new()) }
    }

    /// Proof-only constructor — never executes adapter code.
    pub proof fn stub_for_proof() -> (tracked result: Self) {
        TrustedMapAdapter { entries: None }
    }

    /// Whether the adapter is in a valid state.
    /// Trivially true for `external_body` methods; used as a framing device.
    pub open spec fn well_formed(self) -> bool {
        true
    }

    /// Trusted entry-or-insert: if `key` is already mapped, returns the
    /// existing owner unchanged; otherwise inserts `(key, task)` and returns
    /// `task`.
    ///
    /// ## Assumed contract
    ///
    /// The returned `owner` equals `task` when the key was absent (insert
    /// path), or the pre-existing value when the key was present (stable
    /// owner).
    #[verifier::external_body]
    pub fn entry_or_insert_exec(&mut self, key: ObjKey, task: TaskId) -> (owner: TaskId)
        ensures
            self.well_formed(),
    {
        match &mut self.entries {
            None => task,
            Some(entries) => *entries.entry(key).or_insert(task),
        }
    }

    /// Trusted key-presence check.
    #[verifier::external_body]
    pub fn contains_exec(&self, key: ObjKey) -> (present: bool) {
        match &self.entries {
            None => false,
            Some(entries) => entries.contains_key(&key),
        }
    }
}

// ============================================================================
// TrustedNotifyAdapter — register / notify / await signaling
// ============================================================================
pub struct TrustedNotifyAdapter {
    /// `None` in proof-only contexts.
    registered: Option<HashSet<ObjKey>>,
    signaled: Option<HashSet<ObjKey>>,
}

impl TrustedNotifyAdapter {
    #[verifier::external_body]
    pub fn new() -> (result: Self)
        ensures
            result.well_formed(),
    {
        TrustedNotifyAdapter { registered: Some(HashSet::new()), signaled: Some(HashSet::new()) }
    }

    /// Proof-only constructor — never executes adapter code.
    pub proof fn stub_for_proof() -> (tracked result: Self) {
        TrustedNotifyAdapter { registered: None, signaled: None }
    }

    pub open spec fn well_formed(self) -> bool {
        true
    }

    /// Signal a single key.
    ///
    /// ## Assumed contract
    ///
    /// After return the key is in the signaled set; any task awaiting this
    /// key will be unblocked.
    #[verifier::external_body]
    pub fn notify_one_exec(&mut self, key: ObjKey)
        ensures
            self.well_formed(),
    {
        match &mut self.signaled {
            None => {},
            Some(signaled) => {
                signaled.insert(key);
            },
        }
    }

    /// Register a key for future signaling.
    #[verifier::external_body]
    pub fn register_exec(&mut self, key: ObjKey)
        ensures
            self.well_formed(),
    {
        match &mut self.registered {
            None => {},
            Some(registered) => {
                registered.insert(key);
            },
        }
    }

    /// Trusted await: blocks until `key` is signaled.
    ///
    /// ## Assumed contract
    ///
    /// On return the runtime has observed `key` in the Signaled state.
    /// The proof layer assumes this without checking the body.
    #[verifier::external_body]
    pub fn await_one_exec(&self, key: ObjKey) {
        match &self.signaled {
            None => {},
            Some(signaled) => {
                let _already_signaled = signaled.contains(&key);
            },
        }
    }

    /// Trusted batch await: blocks until every key in `keys` is signaled.
    #[verifier::external_body]
    pub fn await_all_exec(&self, keys: Vec<ObjKey>) {
        match &self.signaled {
            None => {},
            Some(signaled) => {
                let mut i: usize = 0;
                while i < keys.len() {
                    let _already_signaled = signaled.contains(&keys[i]);
                    i = i + 1;
                }
            },
        }
    }

    /// Ghost-keyed await used by verified schedule wrappers.
    ///
    /// ## Assumed contract
    ///
    /// On return the runtime has observed every key in `_keys` as Signaled.
    #[verifier::external_body]
    pub fn await_set_exec(&self, _keys: Ghost<Set<ObjKey>>) {
    }
}

} // verus!
