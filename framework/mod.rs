#![verifier::deprecated_postcondition_mut_ref_style(true)]
#![deny(unsafe_code)]
//! Reusable, mechanism-agnostic verification framework.
//!
//! - types              — ObjId, SeqNum, TaskId, AuthorityId
//! - store              — store handles in ReadWrite and Versioned modes
//! - spec::versions     — advance_head, head_version
//! - spec::sequential   — Transaction, ExecutionState, local model lemmas
//! - spec::task         — task value contracts and conditional value refinement
//! - permissions        — per-object Permit, ObjInvariant
//! - gsm                — object-version protocol and global projection
//! - commit             — commit_one, commit_effects
//! - refinement         — final version equality from access counts and task completion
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
