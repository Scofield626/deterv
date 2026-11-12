//! Bin entry: run the direct verified-runtime smoke cases.
//! Compiled via `scripts/verus-test.sh`.
#[path = "../../framework/mod.rs"]
pub mod framework;
#[path = "../../distributed/proxy/mod.rs"]
pub mod proxy;
#[path = "../support/runtime.rs"]
mod runtime;
#[path = "../../verified_rt/mod.rs"]
pub mod verified_rt;
#[path = "../../distributed/versioned_dependency/mod.rs"]
pub mod versioned_dependency;

mod deterrt;
mod optimistic;
mod proxy_e2e;
mod refinement;
mod smoke;
#[path = "../../verified_optimistic_rt/mod.rs"]
pub mod verified_optimistic_rt;

fn main() {
    optimistic::run();
    smoke::run_smoke_cli();
}
