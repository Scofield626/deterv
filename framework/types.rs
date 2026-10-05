//! Abstract types for Verus verification.
//!
//! These types model the behavior of external types (ObjectID, SequenceNumber)
//! that are used in the dependency controller, plus the small spec-level
//! framework state shared across the refinement proofs.
use vstd::map::Map;
use vstd::prelude::*;
use vstd::set::Set;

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
    /// Whether this sequence number can advance without overflowing.
    pub open spec fn can_advance(self) -> bool {
        self.value < MAX_VERSION
    }

    /// Returns the next sequence number (value + 1) - spec version
    /// Recommends `can_advance` to match executable semantics.
    pub open spec fn next_spec(self) -> SeqNum
        recommends
            self.can_advance(),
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
            self.can_advance(),
        ensures
            result.value == self.value + 1,
    {
        SeqNum { value: self.value + 1 }
    }
}

/// Task identifier type
pub type TaskId = u64;

/// Identity of an object's version authority, shared by its authority and access tokens.
pub type AuthorityId = vstd::tokens::InstanceId;

/// Object key is a tuple of (ObjectId, SequenceNumber)
pub type ObjKey = (ObjId, SeqNum);

/// Maximum concrete sequence number before overflow.
pub const MAX_VERSION: u64 = u64::MAX;

/// Spec-level ghost state tracking per-object committed versions.
///
/// Used by the refinement/determinism theorem as the abstraction target.
/// In the concurrent path, this state is distributed across per-object
/// `ObjInvariant`s — `DepState` exists only at the spec level for proofs.
pub tracked struct DepState {
    pub ghost head: Map<ObjId, SeqNum>,
    pub ghost completed_tasks: Set<TaskId>,
}

/// The initial version constant (matching production code)
pub const INITIAL_VERSION: u64 = 2;

} // verus!
