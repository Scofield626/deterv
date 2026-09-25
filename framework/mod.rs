// Copyright (c) Mysten Labs, Inc.
// SPDX-License-Identifier: Apache-2.0
#![deny(unsafe_code)]
//! Reusable, mechanism-agnostic verification framework.
//!
//! - types              — ObjId, SeqNum, TaskId, DepState
//! - store              — trusted runtime store abstraction
//! - boundary           — advance_head, head_version
//! - concurrent_ghost   — per-object AccessPermit, ObjInvariant
//! - concurrent_boundary — commit_one, commit_effects_concurrent
//! - concurrent_refinement — AccessPermitList ↔ advance_head bridge
//! - sequential_model   — Transaction, ExecutionState
//! - refinement         — abstraction, lifting, determinism theorem
pub mod boundary;
pub mod concurrent_boundary;
pub mod concurrent_ghost;
pub mod concurrent_refinement;
#[verifier::external]
pub mod fxhash;
pub mod refinement;
pub mod sequential_model;
pub mod store;
pub mod types;
pub mod value_model;
pub mod value_refinement;
