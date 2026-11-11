//! Reusable, mechanism-agnostic verification framework.
//!
//! - types              — ObjId, SeqNum, TaskId, AuthorityId
//! - store              — store handles in ReadWrite and Optimistic modes
//! - spec::sequential   — Transaction, access counts
//! - spec::task         — task value contracts and sequential outputs
//! - permissions        — per-object Permit, ObjInvariant
//! - versioned_dependency — VersionedDependency, the contract for passing one version's
//!                          permit, and relay
//! - gsm                — object-version protocol
//! - commit             — commit_one, commit_effects
//! - proof              — model lemmas and value refinement
#![verifier::deprecated_postcondition_mut_ref_style(true)]
#![deny(unsafe_code)]
pub mod commit;
#[verifier::external]
#[path = "../shared/commit_store.rs"]
mod commit_store;
#[verifier::external]
#[path = "../shared/fxhash.rs"]
pub mod fxhash;
pub mod gsm;
pub mod permissions;
pub mod proof;
pub mod spec;
pub mod store;
pub mod types;
pub mod versioned_dependency;
