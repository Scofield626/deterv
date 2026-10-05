#![deny(unsafe_code)]
//! Reusable, mechanism-agnostic verification framework.
//!
//! - types              — ObjId, SeqNum, TaskId, DepState
//! - store              — trusted runtime store abstraction
//! - spec::versions     — advance_head, head_version
//! - spec::sequential   — Transaction, ExecutionState, local model lemmas
//! - permissions        — per-object AccessPermit, ObjInvariant
//! - gsm                — object-version protocol and global projection
//! - commit             — commit_one, commit_effects_concurrent
//! - refinement         — abstraction, lifting, determinism theorem
pub mod commit;
#[verifier::external]
#[path = "../shared/fxhash.rs"]
pub mod fxhash;
pub mod gsm;
pub mod permissions;
pub mod refinement;
pub mod spec;
pub mod store;
pub mod types;
