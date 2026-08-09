// Copyright (c) Mysten Labs, Inc.
// SPDX-License-Identifier: Apache-2.0
//! Bin entry: run the direct verified-runtime throughput benchmark.
//! Compiled via `scripts/verus-bench.sh`.
pub mod framework;
pub mod verified_rt;

fn main() {
    verified_rt::direct::run_throughput_cli();
}
