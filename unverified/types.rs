use serde::{Deserialize, Serialize};

/// Object identifier — plain Rust mirror of `framework::types::ObjId`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord, Serialize, Deserialize)]
pub struct ObjId {
    pub id: u64,
}

impl ObjId {
    pub fn new(id: u64) -> Self {
        Self { id }
    }
}

/// Sequence number — plain Rust mirror of `framework::types::SeqNum`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord, Serialize, Deserialize)]
pub struct SeqNum {
    pub value: u64,
}

impl SeqNum {
    pub fn new(value: u64) -> Self {
        Self { value }
    }

    /// Returns the next sequence number.
    pub fn next(self) -> Self {
        Self {
            value: self.value + 1,
        }
    }
}

/// Task identifier type.
pub type TaskID = u64;

/// The initial version constant (matching production code and Verus model).
pub const INITIAL_VERSION: u64 = 2;
