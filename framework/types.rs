// Copyright (c) Mysten Labs, Inc.
// SPDX-License-Identifier: Apache-2.0
//! Abstract types for Verus verification.
//!
//! These types model the behavior of external types (ObjectID, SequenceNumber)
//! that are used in the dependency controller.
use vstd::prelude::*;

verus! {

/// Abstract model of ObjectID as a unique identifier.
/// Simplified representation for verification purposes.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub struct ObjId {
    pub id: u64,
}

impl View for ObjId {
    type V = u64;

    open spec fn view(&self) -> u64 {
        self.id
    }
}

/// Abstract model of SequenceNumber with verified operations.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub struct SeqNum {
    pub value: u64,
}

impl View for SeqNum {
    type V = u64;

    open spec fn view(&self) -> u64 {
        self.value
    }
}

impl SeqNum {
    /// Returns the next sequence number (value + 1) - spec version
    /// Recommends value < u64::MAX to match executable semantics
    pub open spec fn next_spec(self) -> SeqNum
        recommends
            self.value < u64::MAX,
    {
        SeqNum { value: (self.value + 1) as u64 }
    }

    /// Checks if self > other
    pub open spec fn gt(self, other: SeqNum) -> bool {
        self.value > other.value
    }

    /// Checks if self >= other
    pub open spec fn gte(self, other: SeqNum) -> bool {
        self.value >= other.value
    }

    /// Create a new SeqNum from a u64 value
    pub fn from_u64(v: u64) -> (result: Self)
        ensures
            result.value == v,
    {
        SeqNum { value: v }
    }

    /// Get the next sequence number (executable version)
    pub fn next_exec(self) -> (result: Self)
        requires
            self.value < u64::MAX,
        ensures
            result.value == self.value + 1,
    {
        SeqNum { value: self.value + 1 }
    }
}

/// Task identifier type
pub type TaskId = u64;

/// Object key is a tuple of (ObjectId, SequenceNumber)
pub type ObjKey = (ObjId, SeqNum);

/// Notify state for verification of async signaling
#[derive(Clone, Copy, PartialEq, Eq)]
pub ghost enum NotifyState {
    /// Notify has not been signaled yet
    Pending,
    /// Notify has been signaled
    Signaled,
}

/// The initial version constant (matching production code)
pub const INITIAL_VERSION: u64 = 2;

} // verus!
