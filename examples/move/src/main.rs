//! Compile Move, generate a deterministic workload, and compare both DeterV runners.
use std::num::NonZeroUsize;
use std::time::Instant;

use anyhow::{ensure, Result};
use clap::Parser;
use deterv::unverified_rt::block_stm::{execute_sequential, BlockStmRuntime};
use deterv_move::{MoveExecutor, MoveStore};
use move_core_types::vm_status::VMStatus;

mod workload;
use workload::Workload;

#[derive(Parser)]
#[command(about = "Run real Move bytecode through DeterV's sequential and Block-STM runners")]
struct Config {
    #[arg(long, value_enum, default_value = "uniform")]
    workload: Workload,
    #[arg(long, default_value = "4")]
    workers: NonZeroUsize,
    #[arg(long, default_value = "1000")]
    tasks: usize,
    #[arg(long, default_value = "1000")]
    objects: u64,
    #[arg(long, default_value = "3")]
    rounds: NonZeroUsize,
    #[arg(long, default_value = "100")]
    iterations: u64,
    #[arg(long, default_value = "1")]
    seed: u64,
}

fn main() -> Result<()> {
    let config = Config::parse();
    let modules = workload::compile()?;
    let generated = workload::generate(
        config.workload,
        config.tasks,
        config.objects,
        config.iterations,
        config.seed,
    )?;
    let sequential_store = MoveStore::new(generated.initial.clone());
    let mut executor = MoveExecutor::new(&sequential_store, modules.clone());
    let store = MoveStore::new(generated.initial.clone());
    let mut runtime = BlockStmRuntime::new(store.clone(), config.workers, || {
        MoveExecutor::new(&store, modules.clone())
    });
    println!("mode,workload,workers,tasks,objects,iterations,seed,round,elapsed_ns,store_apply_ns,executions,validations,aborts,dependency_waits");
    // Warm code caches and workers once; reset only resources between measured blocks.
    for round in 0..=config.rounds.get() {
        sequential_store.reset(&generated.initial);
        runtime.store().reset(&generated.initial);
        let tasks = generated.tasks.clone();
        let mut sequential = || {
            let start = Instant::now();
            let result = execute_sequential(&sequential_store, &mut executor, &generated.tasks);
            (start.elapsed(), result)
        };
        let concurrent = || {
            let start = Instant::now();
            let result = runtime.run_block(tasks);
            (start.elapsed(), result)
        };
        let ((sequential_time, expected), (concurrent_time, output)) = if round % 2 == 0 {
            (sequential(), concurrent())
        } else {
            let output = concurrent();
            (sequential(), output)
        };
        let expected = expected.map_err(|error| anyhow::anyhow!("{error}"))?;
        let output = output.map_err(|error| anyhow::anyhow!("{error}"))?;
        ensure!(
            expected
                .iter()
                .all(|output| output.status == VMStatus::Executed),
            "Move transaction failed"
        );
        ensure!(
            sequential_store.snapshot() == generated.expected,
            "sequential state differs from counter oracle"
        );
        ensure!(
            output.results == expected,
            "Move outputs differ between runners"
        );
        ensure!(
            runtime.store().snapshot() == generated.expected,
            "concurrent state differs from counter oracle"
        );
        if round == 0 {
            continue;
        }
        let workload = format!("{:?}", config.workload).to_lowercase();
        let Config {
            workers,
            tasks,
            objects,
            iterations,
            seed,
            ..
        } = &config;
        println!("sequential,{workload},1,{tasks},{objects},{iterations},{seed},{round},{},,{tasks},0,0,0", sequential_time.as_nanos());
        println!("block-stm,{workload},{workers},{tasks},{objects},{iterations},{seed},{round},{},{},{},{},{},{}",
            concurrent_time.as_nanos(), output.store_apply_time.as_nanos(), output.stats.executions,
            output.stats.validations, output.stats.aborts, output.stats.dependency_waits);
    }
    Ok(())
}

#[cfg(test)]
mod tests;
