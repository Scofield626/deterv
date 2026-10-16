#![verifier::deprecated_postcondition_mut_ref_style(true)]
#![deny(unsafe_code)]
//! Reusable, mechanism-agnostic verification framework.
//!
//! - types              — ObjId, SeqNum, TaskId, AuthorityId
//! - store              — store handles in ReadWrite and Versioned modes
//! - versioned_store    — verified storage with per-object versions for optimistic epochs
//! - spec::versions     — advance_head, head_version
//! - spec::sequential   — Transaction, ExecutionState, local model lemmas
//! - permissions        — per-object Permit, ObjInvariant
//! - gsm                — object-version protocol and global projection
//! - commit             — commit_one, commit_effects
//! - refinement         — final version equality from counts and completion
pub mod commit;
#[verifier::external]
#[path = "../shared/commit_store.rs"]
mod commit_store;
#[verifier::external]
#[path = "../shared/fxhash.rs"]
pub mod fxhash;
pub mod gsm;
pub mod permissions;
pub mod refinement;
pub mod spec;
pub mod store;
pub mod types;
pub mod versioned_store;
