// Copyright (c) Mysten Labs, Inc.
// SPDX-License-Identifier: Apache-2.0
use std::collections::{HashMap, HashSet};
use std::env;
use std::process;
use std::vec::Vec;

#[path = "../../framework/mod.rs"]
pub mod framework;
#[path = "../../harness/runtime.rs"]
mod runtime;
#[path = "../../verified_rt/mod.rs"]
pub mod verified_rt;

mod runner;
mod workload;

use runner::run_throughput_round;

const DEFAULT_OBJ_STORE_SIZE: u64 = 10_000;
const DEFAULT_REQUEST_NUM: usize = 30;
const DEFAULT_OBJ_PER_REQ: usize = 2;
const DEFAULT_WORKER_THREADS: usize = 4;
const DEFAULT_BENCH_RUNS: usize = 3;
const DEFAULT_SPIN_ITERS: u64 = 0;
const DEFAULT_SEED: u64 = 7;
const INITIAL_VERSION: u64 = 2;

type RequestPattern = Vec<u64>;
type MaterializedRequest = Vec<(u64, u64)>;

struct ThroughputConfig {
    obj_store_size: u64,
    request_num: usize,
    obj_per_req: usize,
    worker_threads: usize,
    rounds: usize,
    spin_iters: u64,
    seed: u64,
}

struct Workload {
    requests: Vec<MaterializedRequest>,
    touched_objs: Vec<u64>,
}

struct Lcg {
    state: u64,
}

impl Lcg {
    fn new(seed: u64) -> Self {
        Self { state: seed }
    }

    fn next_u64(&mut self) -> u64 {
        self.state = self
            .state
            .wrapping_mul(6364136223846793005)
            .wrapping_add(1442695040888963407);
        self.state
    }

    fn gen_range(&mut self, upper: u64) -> u64 {
        self.next_u64() % upper
    }
}

impl ThroughputConfig {
    fn parse() -> Self {
        let mut config = Self {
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
    println!("Direct throughput benchmark for the real verified runtime");
    println!();
    println!("Flags:");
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

fn generate_patterns(config: &ThroughputConfig) -> Vec<RequestPattern> {
    let mut rng = Lcg::new(config.seed);
    let mut requests = Vec::with_capacity(config.request_num);

    for _ in 0..config.request_num {
        let mut set = HashSet::with_capacity(config.obj_per_req);
        while set.len() < config.obj_per_req {
            set.insert(rng.gen_range(config.obj_store_size));
        }
        requests.push(set.into_iter().collect());
    }

    requests
}

fn materialize_workload(patterns: &[RequestPattern]) -> Workload {
    let mut current_seq: HashMap<u64, u64> = HashMap::new();
    let mut requests = Vec::with_capacity(patterns.len());
    let mut touched_objs = HashSet::new();

    for pattern in patterns {
        let mut request = Vec::with_capacity(pattern.len());
        for obj_id in pattern {
            touched_objs.insert(*obj_id);
            let seq = current_seq.entry(*obj_id).or_insert(INITIAL_VERSION);
            request.push((*obj_id, *seq));
            *seq += 1;
        }
        requests.push(request);
    }

    let mut touched_objs: Vec<u64> = touched_objs.into_iter().collect();
    touched_objs.sort_unstable();

    Workload {
        requests,
        touched_objs,
    }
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
    if config.request_num > DEFAULT_REQUEST_NUM || config.obj_per_req > DEFAULT_OBJ_PER_REQ {
        eprintln!(
            "warning: larger or wider workloads currently risk stalling the direct verified runtime; scale up gradually"
        );
    }
    println!("Generating workload...");

    let patterns = generate_patterns(&config);
    let workload = materialize_workload(&patterns);
    println!("Touched objects: {}", workload.touched_objs.len());

    let mut throughputs = Vec::with_capacity(config.rounds);
    for round in 0..config.rounds {
        let throughput = run_throughput_round(
            config.worker_threads,
            config.spin_iters,
            &workload.touched_objs,
            &workload.requests,
        );
        println!("  round {}: {:>10.0} req/s", round + 1, throughput);
        throughputs.push(throughput);
    }

    let median = median(throughputs);
    println!("  median: {:>10.0} req/s", median);
}
