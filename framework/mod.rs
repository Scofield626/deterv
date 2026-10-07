#![verifier::deprecated_postcondition_mut_ref_style(true)]
#![deny(unsafe_code)]
//! Reusable, mechanism-agnostic verification framework.
//!
//! - types              — ObjId, SeqNum, TaskId, AuthorityId
//! - store              — trusted runtime store abstraction
//! - spec::versions     — advance_head, head_version
//! - spec::sequential   — Transaction, ExecutionState, local model lemmas
//! - permissions        — per-object AccessPermit, ObjInvariant
//! - gsm                — object-version protocol and global projection
//! - commit             — commit_one, commit_effects_concurrent
//! - refinement         — final version equality from counts and completion
pub mod commit;
#[verifier::external]
#[path = "../shared/fxhash.rs"]
pub mod fxhash;
pub mod gsm;
pub mod permissions;
pub mod refinement;
pub mod spec;
pub mod store;
pub mod task;
pub mod types;
