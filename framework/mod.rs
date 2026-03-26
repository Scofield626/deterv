// Copyright (c) Mysten Labs, Inc.
// SPDX-License-Identifier: Apache-2.0
#![deny(unsafe_code)]
//! Reusable, mechanism-agnostic verification framework.
//!
//! - types          — ObjId, SeqNum, TaskId
//! - ghost_state    — DepState, TaskPermit, resolved
//! - store          — trusted runtime store abstraction for exec commits
//! - boundary       — commit_effects contract + monotonicity
//! - concurrent_ghost / concurrent_boundary / concurrent_refinement
//!                  — per-object concurrent commit API
//! - sequential_model — Transaction, ExecutionState
//! - refinement     — Abstraction (direct projection), lifting, determinism theorem
pub mod boundary;
pub mod concurrent_boundary;
pub mod concurrent_ghost;
pub mod concurrent_refinement;
pub mod ghost_state;
pub mod refinement;
pub mod sequential_model;
pub mod store;
pub mod types;
