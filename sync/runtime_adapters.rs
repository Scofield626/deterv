// Copyright (c) Mysten Labs, Inc.
// SPDX-License-Identifier: Apache-2.0
//! Runtime adapter placeholders for the VerusSync migration track.
//!
//! These are executable stubs for Phase A. They will be replaced by trusted
//! wrappers over concrete runtime primitives (DashMap / Notify) in later phases.
use crate::types::*;
use std::collections::{HashMap, HashSet};
use vstd::prelude::*;

verus! {

pub struct TrustedMapAdapter {
    entries: Option<HashMap<ObjKey, TaskId>>,
}

impl TrustedMapAdapter {
    #[verifier::external_body]
    pub fn new() -> (result: Self) {
        TrustedMapAdapter { entries: Some(HashMap::new()) }
    }

    /// Proof-only constructor used by proof wrappers that never execute adapter code.
    pub proof fn stub_for_proof() -> (tracked result: Self) {
        TrustedMapAdapter { entries: None }
    }

    /// Trusted executable entry-or-insert behavior with stable owner once inserted.
    #[verifier::external_body]
    pub fn entry_or_insert_exec(&mut self, key: ObjKey, task: TaskId) -> (owner: TaskId) {
        match &mut self.entries {
            None => task,
            Some(entries) => *entries.entry(key).or_insert(task),
        }
    }

    #[verifier::external_body]
    pub fn contains_exec(&self, key: ObjKey) -> (present: bool) {
        match &self.entries {
            None => false,
            Some(entries) => entries.contains_key(&key),
        }
    }
}

pub struct TrustedNotifyAdapter {
    registered: Option<HashSet<ObjKey>>,
    signaled: Option<HashSet<ObjKey>>,
}

impl TrustedNotifyAdapter {
    #[verifier::external_body]
    pub fn new() -> (result: Self) {
        TrustedNotifyAdapter { registered: Some(HashSet::new()), signaled: Some(HashSet::new()) }
    }

    /// Proof-only constructor used by proof wrappers that never execute adapter code.
    pub proof fn stub_for_proof() -> (tracked result: Self) {
        TrustedNotifyAdapter { registered: None, signaled: None }
    }

    #[verifier::external_body]
    pub fn notify_one_exec(&mut self, key: ObjKey) {
        match &mut self.signaled {
            None => {},
            Some(signaled) => {
                signaled.insert(key);
            },
        }
    }

    #[verifier::external_body]
    pub fn register_exec(&mut self, key: ObjKey) {
        match &mut self.registered {
            None => {},
            Some(registered) => {
                registered.insert(key);
            },
        }
    }
}

} // verus!
