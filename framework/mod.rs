// Copyright (c) Mysten Labs, Inc.
// SPDX-License-Identifier: Apache-2.0
#![deny(unsafe_code)]
//! Reusable, mechanism-agnostic verification framework.
//!
//! - types          — ObjId, SeqNum, TaskId
//! - ghost_state    — DepState, Permit, resolved
//! - boundary       — commit_effects contract + monotonicity
//! - sequential_model — Transaction, ExecutionState
//! - refinement     — Abstraction (direct projection), lifting, determinism theorem
pub mod boundary;
pub mod ghost_state;
pub mod refinement;
pub mod sequential_model;
pub mod types;
