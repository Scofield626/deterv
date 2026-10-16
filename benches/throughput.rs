use std::env;
use std::process;
use std::vec::Vec;

#[path = "../framework/mod.rs"]
pub mod framework;
#[path = "../tests/support/runtime.rs"]
mod runtime;
#[path = "../verified_optimistic_rt/mod.rs"]
pub mod verified_optimistic_rt;
#[path = "../verified_rt/mod.rs"]
pub mod verified_rt;

#[verifier::external]
#[path = "../unverified_rt/mod.rs"]
pub mod unverified_rt;

#[path = "support/runner.rs"]
mod runner;
#[path = "support/workload.rs"]
mod workload;

use runner::{run_optimistic_round, run_throughput_round, run_unverified_optimistic_round};
use workload::{generate_workload, Dist, WorkloadParams};

const DEFAULT_OBJ_STORE_SIZE: u64 = 10_000;
const DEFAULT_REQUEST_NUM: usize = 30;
const DEFAULT_OBJ_PER_REQ: usize = 2;
const DEFAULT_WORKER_THREADS: usize = 4;
const DEFAULT_BENCH_RUNS: usize = 3;
const DEFAULT_SPIN_ITERS: u64 = 0;
const DEFAULT_SEED: u64 = 7;

#[derive(Clone, Copy, PartialEq)]
enum Mode {
    Scheduling,
    PessimisticCounters,
    OptimisticCounters,
    UnverifiedOptimisticCounters,
    CompareCounters,
}

struct ThroughputConfig {
    mode: Mode,
    dist: Dist,
    obj_store_size: u64,
    request_num: usize,
    obj_per_req: usize,
    worker_threads: usize,
    rounds: usize,
    spin_iters: u64,
    seed: u64,
}

impl ThroughputConfig {
    fn parse() -> Self {
        let mut config = Self {
            mode: Mode::Scheduling,
            dist: Dist::Uniform,
            obj_store_size: DEFAULT_OBJ_STORE_SIZE,
            request_num: DEFAULT_REQUEST_NUM,
            obj_per_req: DEFAULT_OBJ_PER_REQ,
            worker_threads: DEFAULT_WORKER_THREADS,
            rounds: DEFAULT_BENCH_RUNS,
            spin_iters: DEFAULT_SPIN_ITERS,
            seed: DEFAULT_SEED,
        };

        let mut args = env::args().skip(1);
        while let Some(flag) = args.next() {
            match flag.as_str() {
                "--help" | "-h" => {
                    print_help();
                    process::exit(0);
                }
                "--mode" => {
                    config.mode = match args.next().unwrap_or_else(|| die_missing(&flag)).as_str() {
                        "scheduling" => Mode::Scheduling,
                        "pessimistic-counters" => Mode::PessimisticCounters,
                        "optimistic-counters" => Mode::OptimisticCounters,
                        "unverified-optimistic-counters" => Mode::UnverifiedOptimisticCounters,
                        "compare-counters" => Mode::CompareCounters,
                        _ => die("invalid --mode (see --help)"),
                    };
                }
                "--dist" => {
                    config.dist = args
                        .next()
                        .unwrap_or_else(|| die_missing(&flag))
                        .parse()
                        .unwrap_or_else(|e| die(e));
                }
                "--obj-store-size" => {
                    config.obj_store_size = parse_u64_flag(&flag, args.next());
                }
                "--requests" => {
                    config.request_num = parse_usize_flag(&flag, args.next());
                }
                "--objs-per-req" => {
                    config.obj_per_req = parse_usize_flag(&flag, args.next());
                }
                "--workers" => {
                    config.worker_threads = parse_usize_flag(&flag, args.next());
                }
                "--rounds" => {
                    config.rounds = parse_usize_flag(&flag, args.next());
                }
                "--spin-iters" => {
                    config.spin_iters = parse_u64_flag(&flag, args.next());
                }
                "--seed" => {
                    config.seed = parse_u64_flag(&flag, args.next());
                }
                _ => die(&format!("unknown flag: {flag}")),
            }
        }

        if config.worker_threads == 0 {
            die("--workers must be > 0");
        }
        if config.obj_per_req == 0 {
            die("--objs-per-req must be > 0");
        }
        if config.request_num == 0 {
            die("--requests must be > 0");
        }
        if config.obj_store_size < config.obj_per_req as u64 {
            die("--obj-store-size must be >= --objs-per-req");
        }
        if config.rounds == 0 {
            die("--rounds must be > 0");
        }

        config
    }
}

fn print_help() {
    println!("Throughput benchmarks for pessimistic and optimistic runtimes");
    println!();
    println!("Flags:");
    println!("  --mode <name>         scheduling (default), pessimistic-counters,");
    println!("                        optimistic-counters, unverified-optimistic-counters,");
    println!("                        compare-counters (all three counter runners)");
    println!("  --dist <name>         uniform (default) or zipf-<theta>, 0 < theta < 1");
    println!("  --workers <n>         Worker threads (default: {DEFAULT_WORKER_THREADS})");
    println!("  --requests <n>        Requests per round (default: {DEFAULT_REQUEST_NUM})");
    println!("  --objs-per-req <n>    Objects per request (default: {DEFAULT_OBJ_PER_REQ})");
    println!("  --obj-store-size <n>  Object pool size (default: {DEFAULT_OBJ_STORE_SIZE})");
    println!("  --rounds <n>          Number of rounds (default: {DEFAULT_BENCH_RUNS})");
    println!("  --spin-iters <n>      Spin iterations per task (default: {DEFAULT_SPIN_ITERS})");
    println!("  --seed <n>            Workload seed (default: {DEFAULT_SEED})");
}

fn parse_usize_flag(flag: &str, value: Option<String>) -> usize {
    value
        .unwrap_or_else(|| die_missing(flag))
        .parse::<usize>()
        .unwrap_or_else(|_| die(&format!("invalid value for {flag}")))
}

fn parse_u64_flag(flag: &str, value: Option<String>) -> u64 {
    value
        .unwrap_or_else(|| die_missing(flag))
        .parse::<u64>()
        .unwrap_or_else(|_| die(&format!("invalid value for {flag}")))
}

fn die_missing(flag: &str) -> ! {
    die(&format!("missing value for {flag}"))
}

fn die(message: &str) -> ! {
    eprintln!("{message}");
    process::exit(2);
}

fn median(mut values: Vec<f64>) -> f64 {
    values.sort_by(|a, b| a.partial_cmp(b).unwrap());
    let mid = values.len() / 2;
    if values.len().is_multiple_of(2) {
        (values[mid - 1] + values[mid]) / 2.0
    } else {
        values[mid]
    }
}

fn main() {
    let config = ThroughputConfig::parse();
    println!(
        "Config: {} tasks, {} objs/req, {} obj pool, {} workers, {} spin iters, seed {}",
        config.request_num,
        config.obj_per_req,
        config.obj_store_size,
        config.worker_threads,
        config.spin_iters,
        config.seed
    );
    if matches!(
        config.mode,
        Mode::Scheduling | Mode::PessimisticCounters | Mode::CompareCounters
    ) && (config.request_num > DEFAULT_REQUEST_NUM || config.obj_per_req > DEFAULT_OBJ_PER_REQ)
    {
        eprintln!(
            "warning: larger or wider workloads currently risk stalling the direct verified runtime; scale up gradually"
        );
    }
    println!("Generating {} workload...", config.dist.label());

    let workload = generate_workload(
        config.dist,
        &WorkloadParams {
            obj_store_size: config.obj_store_size,
            request_num: config.request_num,
            obj_per_req: config.obj_per_req,
            seed: config.seed,
        },
    );
    println!("Touched objects: {}", workload.touched_objs.len());

    let modes: &[_] = match config.mode {
        Mode::CompareCounters => &[
            Mode::PessimisticCounters,
            Mode::OptimisticCounters,
            Mode::UnverifiedOptimisticCounters,
        ],
        _ => std::slice::from_ref(&config.mode),
    };
    for &mode in modes {
        let label = match mode {
            Mode::Scheduling => "verified pessimistic (scheduling)",
            Mode::PessimisticCounters => "verified pessimistic (counters)",
            Mode::OptimisticCounters => "verified optimistic (counters)",
            Mode::UnverifiedOptimisticCounters => "unverified optimistic (counters)",
            Mode::CompareCounters => unreachable!(),
        };
        println!("{label}:");
        let mut throughputs = Vec::with_capacity(config.rounds);
        for round in 0..config.rounds {
            let throughput = if mode == Mode::OptimisticCounters {
                run_optimistic_round(config.worker_threads, config.spin_iters, &workload.requests)
            } else if mode == Mode::UnverifiedOptimisticCounters {
                run_unverified_optimistic_round(
                    config.worker_threads,
                    config.spin_iters,
                    &workload.requests,
                )
            } else {
                run_throughput_round(
                    config.worker_threads,
                    config.spin_iters,
                    &workload.touched_objs,
                    &workload.requests,
                    mode == Mode::PessimisticCounters,
                )
            };
            println!("  round {}: {:>10.0} req/s", round + 1, throughput);
            throughputs.push(throughput);
        }

        let median = median(throughputs);
        println!("  median: {:>10.0} req/s", median);
    }
}
