// Copyright (c) Mysten Labs, Inc.
// SPDX-License-Identifier: Apache-2.0
//! Verus verification module for VersionedDependencyController
//!
//! This module provides formal verification of the dependency controller's
//! correctness properties using the Verus verification tool.
//!
//! To verify, run: `verus src/executor/verus_verification/mod.rs`
pub mod concurrent_map;
pub mod get_prior_deps;
pub mod task_ordering;
pub mod types;

// Phase 2: Refinement proof modules
pub mod lifting;
pub mod next_writer;
pub mod refinement;
pub mod sequential_model;

// Phase A: VerusSync executable-verification track
pub mod sync;
