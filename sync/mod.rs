// Copyright (c) Mysten Labs, Inc.
// SPDX-License-Identifier: Apache-2.0
//! VerusSync verification track for deterministic execution.
//!
//! ## Reading order
//!
//! 1. `vdc_sm`           — protocol state machine + readiness predicate
//! 2. `vdc_api`          — struct, constructors, three {P} op {Q} operations
//! 3. `refines_spec`     — bridge to existing determinism theorem
//! 4. `runtime_adapters` — trusted boundary details
//! 5. `harness`          — usage examples and interleaving checks
pub mod harness;
pub mod refines_spec;
pub mod runtime_adapters;
pub mod vdc_api;
pub mod vdc_sm;
