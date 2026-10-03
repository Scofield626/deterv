// Copyright (c) Mysten Labs, Inc.
// SPDX-License-Identifier: Apache-2.0
//! Bin entry: run the direct verified-runtime smoke cases.
//! Compiled via `scripts/verus-test.sh`.
#[path = "../../framework/mod.rs"]
pub mod framework;
#[path = "../../harness/runtime.rs"]
mod runtime;
#[path = "../../verified_rt/mod.rs"]
pub mod verified_rt;

mod refinement;
mod smoke;

fn main() {
    smoke::run_smoke_cli();
}
