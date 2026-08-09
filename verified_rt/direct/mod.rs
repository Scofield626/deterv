// Copyright (c) Mysten Labs, Inc.
// SPDX-License-Identifier: Apache-2.0
//! Direct smoke/benchmark helpers for the verified runtime.
//!
//! These helpers compile through the Verus toolchain and execute the real
//! `verified_rt` implementation. They are intentionally separate from the
//! Cargo mirror benchmarks in `benches/`.
pub mod bench_support;
mod harness;
mod smoke;
mod throughput;

pub use bench_support::{
    calibrate_spin_iters, generate_workload, measure_work, median_stats, Dist, RoundStats,
    Workload, WorkloadParams,
};
pub use harness::run_round_verified;
pub use smoke::run_smoke_cli;
pub use throughput::run_throughput_cli;
