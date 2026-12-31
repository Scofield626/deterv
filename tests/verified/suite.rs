//! Runtime tests compiled by scripts/verus-test.sh.
#[path = "../../framework/mod.rs"]
pub mod framework;
#[path = "../../verified/mod.rs"]
pub mod verified;

mod harness;
mod opt;
mod pes;
mod refinement;

fn main() {
    opt::run();
    pes::run_smoke_cli();
}
