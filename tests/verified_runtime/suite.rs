//! Bin entry: run the direct verified-runtime smoke cases.
//! Compiled via `scripts/verus-test.sh`.
#[path = "../../framework/mod.rs"]
pub mod framework;
#[path = "../support/runtime.rs"]
mod runtime;
#[path = "../../verified_rt/mod.rs"]
pub mod verified_rt;

mod block_stm_captured_reads;
mod block_stm_reads;
mod block_stm_write_batch;
mod optimistic;
mod refinement;
mod smoke;
#[path = "../../verified_block_stm/mod.rs"]
mod verified_block_stm;
#[path = "../../verified_optimistic_rt/mod.rs"]
pub mod verified_optimistic_rt;

fn main() {
    block_stm_captured_reads::run();
    block_stm_write_batch::run();
    block_stm_reads::run();
    optimistic::run();
    smoke::run_smoke_cli();
}
