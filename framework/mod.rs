// Copyright (c) Mysten Labs, Inc.
// SPDX-License-Identifier: Apache-2.0
#![deny(unsafe_code)]
//! Reusable, mechanism-agnostic verification framework.
//!
//! - types              — ObjId, SeqNum, TaskId
//! - ghost_state        — DepState (spec-level abstraction target)
//! - store              — trusted runtime store abstraction
//! - boundary           — advance_head, head_version, commutativity
//! - concurrent_ghost   — per-object WritePermit, ObjInvariant
//! - concurrent_boundary — commit_one, commit_effects_concurrent
//! - concurrent_refinement — WritePermitList ↔ advance_head bridge
//! - sequential_model   — Transaction, ExecutionState
//! - refinement         — abstraction, lifting, determinism theorem
pub mod boundary;
pub mod concurrent_boundary;
pub mod concurrent_ghost;
pub mod concurrent_refinement;
pub mod ghost_state;
pub mod refinement;
pub mod sequential_model;
pub mod store;
pub mod types;
