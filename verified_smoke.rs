// Copyright (c) Mysten Labs, Inc.
// SPDX-License-Identifier: Apache-2.0
//! Bin entry: run the direct verified-runtime smoke cases.
//! Compiled via `scripts/verus-test.sh`.
pub mod framework;
pub mod verified_rt;

fn main() {
    verified_rt::direct::run_smoke_cli();
}
