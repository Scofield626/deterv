// Copyright (c) Mysten Labs, Inc.
// SPDX-License-Identifier: Apache-2.0
//! Verified deterministic execution via the `{await; exec; notify}` pattern.
//!
//! ## Reusable framework (application-agnostic)
//!
//! 1. `sync_sm`    — tokenized state machine + readiness predicate
//! 2. `sync_api`   — `VerifiedSyncExec` struct, two Hoare-triple operations
//!
//! ## VDC-specific instantiation
//!
//! 3. `vdc_register`    — multi-object versioned dependency registration
//! 4. `refines_spec`    — refinement bridge to determinism theorem
//!
//! ## Supporting
//!
//! 5. `runtime_adapters` — trusted boundary (`#[verifier::external_body]`)
//! 6. `harness`          — usage examples and interleaving checks
pub mod harness;
pub mod refines_spec;
pub mod runtime_adapters;
pub mod sync_api;
pub mod sync_sm;
pub mod vdc_register;
