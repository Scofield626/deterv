// Copyright (c) Mysten Labs, Inc.
// SPDX-License-Identifier: Apache-2.0
//! VerusSync verification track for deterministic execution.
//!
//! ## Public API
//!
//! The canonical Hoare-triple API is in `hoare_api`.  All other modules are
//! internal proof infrastructure or test harnesses.
//!
//! ## Reading order
//!
//! 1. `vdc_sm`              — protocol state machine
//! 2. `vdc_core`            — struct, constructors, private transitions
//! 3. `hoare_api`           — three canonical {P} op {Q} operations
//! 4. `schedule_contract`   — tool-agnostic readiness predicate + permit
//! 5. `scheduler_notify_await` — concrete scheduler readiness proof
//! 6. `refines_spec`        — bridge to existing determinism theorem
//! 7. `harness`             — usage examples and interleaving checks
//! 8. `runtime_adapters`    — trusted boundary details
pub mod harness;
pub mod hoare_api;
pub mod refines_spec;
pub mod runtime_adapters;
pub mod schedule_contract;
pub mod scheduler_notify_await;
pub mod vdc_core;
pub mod vdc_sm;
