// Copyright (c) Mysten Labs, Inc.
// SPDX-License-Identifier: Apache-2.0
//! Runtime adapter placeholders for the VerusSync migration track.
//!
//! These are executable stubs for Phase A. They will be replaced by trusted
//! wrappers over concrete runtime primitives (DashMap / Notify) in later phases.
use crate::types::*;
use vstd::prelude::*;

verus! {

pub struct TrustedMapAdapter {}

impl TrustedMapAdapter {
    pub fn new() -> (result: Self) {
        TrustedMapAdapter {  }
    }

    pub fn entry_or_insert_exec(&self, _key: ObjKey, task: TaskId) -> (owner: TaskId)
        ensures
            owner == task,
    {
        task
    }

    pub fn contains_exec(&self, _key: ObjKey) -> (present: bool) {
        false
    }
}

pub struct TrustedNotifyAdapter {}

impl TrustedNotifyAdapter {
    pub fn new() -> (result: Self) {
        TrustedNotifyAdapter {  }
    }

    pub fn notify_one_exec(&self, _key: ObjKey) {
    }

    pub fn register_exec(&self, _key: ObjKey) {
    }
}

} // verus!
