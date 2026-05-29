// Copyright (c) Mysten Labs, Inc.
// SPDX-License-Identifier: Apache-2.0
//! Direct smoke/benchmark helpers for the verified runtime.
//!
//! These helpers compile through the Verus toolchain and execute the real
//! `verified_rt` implementation. They are intentionally separate from the
//! Cargo mirror benchmarks in `benches/`.
mod harness;
mod smoke;
mod throughput;

pub use smoke::run_smoke_cli;
pub use throughput::run_throughput_cli;
