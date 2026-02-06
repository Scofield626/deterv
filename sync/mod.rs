// Copyright (c) Mysten Labs, Inc.
// SPDX-License-Identifier: Apache-2.0
//! VerusSync migration track for executable protocol verification.
//!
//! This module is kept separate from the existing spec-only proof pipeline so
//! transition-backed executable verification can evolve independently.
pub mod harness;
pub mod refines_spec;
pub mod runtime_adapters;
pub mod schedule_contract;
pub mod scheduler_notify_await;
pub mod vdc_exec;
pub mod vdc_sm;
