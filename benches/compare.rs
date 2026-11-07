//! Compare verified and unverified pessimistic and optimistic runtimes, and Aptos Block-STM,
//! over one pre-generated workload, with calibrated per-task work and tail-latency capture.
//!
//! The runtimes live in one binary. The unverified runtimes link from the Cargo library,
//! which builds the generated Aptos sources and keeps them and tokio out of Verus.
//! Compiled via `scripts/verus-compare.sh`.
//!
//! Methodology mirrors tokio-boc: pre-generated replayable request stream,
//! calibrated spin emulating real work, per-task latency, throughput.
#[path = "../framework/mod.rs"]
pub mod framework;
#[path = "../tests/support/runtime.rs"]
mod runtime;
#[path = "../verified_optimistic_rt/mod.rs"]
pub mod verified_optimistic_rt;
#[path = "../verified_rt/mod.rs"]
pub mod verified_rt;

#[path = "support/optimistic.rs"]
mod optimistic;
#[path = "support/runner.rs"]
mod runner;
#[path = "support/workload.rs"]
mod workload;

use deterv::unverified_rt;

// Every runtime in this binary uses jemalloc.
// The dispatcher allocates task state, and worker threads free it.
// glibc malloc takes the dispatcher's arena lock for each such free.
#[global_allocator]
static ALLOCATOR: tikv_jemallocator::Jemalloc = tikv_jemallocator::Jemalloc;

// jemalloc reads its startup options from this C string when it initializes.
// tikv-jemalloc-sys prefixes jemalloc symbols with `_rjem_`; jemalloc ignores a misnamed symbol.
// jemalloc reads the slice's data pointer as `const char *`, so the string ends with NUL.
// Dirty pages are freed but resident; muzzy pages are freed and lazily reclaimable by the kernel.
// A decay time of -1 never returns either kind to the OS, so memory stays at its peak until exit.
// Default decay made reused pages fault back in.
#[allow(non_upper_case_globals)]
#[export_name = "_rjem_malloc_conf"]
pub static malloc_conf: &[u8] = b"dirty_decay_ms:-1,muzzy_decay_ms:-1\0";

use std::env;
use std::process;
use std::sync::Arc;
use std::time::{Duration, Instant};

use optimistic::{
    run_round_block_stm, run_round_unverified_optimistic, run_round_verified_optimistic,
};
use runner::run_round_verified;
use runtime::Reader;
use workload::{
    calibrate_spin_iters, calibrated_work, die, generate_workload, measure_work, median_stats,
    poisson_arrivals, spin_until, summarize, CachePadded, Completion, Dist, RoundStats,
    WorkloadParams,
};

use unverified_rt::{spawn_task, ObjId, SeqNum, VersionedDependencyController};

#[derive(Clone, Copy)]
enum Runtime {
    Verified,
    Unverified,
    VerifiedOptimistic,
    UnverifiedOptimistic,
    BlockStm,
}

impl Runtime {
    fn label(self) -> &'static str {
        match self {
            Self::Verified => "verified",
            Self::Unverified => "unverified",
            Self::VerifiedOptimistic => "verified-optimistic",
            Self::UnverifiedOptimistic => "unverified-optimistic",
            Self::BlockStm => "block-stm",
        }
    }

    fn optimistic(self) -> bool {
        matches!(
            self,
            Self::VerifiedOptimistic | Self::UnverifiedOptimistic | Self::BlockStm
        )
    }
}

// ---------------------------------------------------------------------------
// Config
// ---------------------------------------------------------------------------

struct Config {
    workers: usize,
    request_num: usize,
    epoch_sizes: Vec<usize>,
    obj_per_req: usize,
    obj_store_size: u64,
    work_us: u64,
    rounds: usize,
    seed: u64,
    dists: Vec<Dist>,
    /// Open-loop offered rates (requests/sec). Each runtime is replayed at
    /// each of these fixed Poisson rates.
    rates: Vec<f64>,
    /// Latency is sampled: record 1 in every `lat_stride` tasks (1 = all).
    lat_stride: u64,
    runtimes: Vec<Runtime>,
}

impl Config {
    fn default() -> Self {
        Self {
            workers: 16,
            request_num: 1_000_000,
            epoch_sizes: vec![1_000, 10_000, 100_000],
            obj_per_req: 10,
            obj_store_size: 10_000_000,
            work_us: 50,
            rounds: 1,
            seed: 7,
            dists: vec![
                Dist::Uniform,
                Dist::Zipf(0.5),
                Dist::Zipf(0.75),
                Dist::Zipf(0.9),
            ],
            rates: vec![50_000.0, 100_000.0, 200_000.0],
            lat_stride: 100,
            runtimes: vec![
                Runtime::Verified,
                Runtime::Unverified,
                Runtime::VerifiedOptimistic,
                Runtime::UnverifiedOptimistic,
                Runtime::BlockStm,
            ],
        }
    }
}

fn parse_dist(s: &str) -> Dist {
    if s == "uniform" {
        Dist::Uniform
    } else if let Some(theta) = s.strip_prefix("zipf-") {
        Dist::Zipf(
            theta
                .parse::<f64>()
                .unwrap_or_else(|_| die(&format!("bad zipf theta: {s}"))),
        )
    } else {
        die(&format!(
            "unknown dist: {s} (use 'uniform' or 'zipf-<theta>')"
        ))
    }
}

fn parse_config() -> Config {
    let mut c = Config::default();
    let mut args = env::args().skip(1);
    while let Some(flag) = args.next() {
        let mut val = || {
            args.next()
                .unwrap_or_else(|| die(&format!("missing value for {flag}")))
        };
        match flag.as_str() {
            "-h" | "--help" => {
                print_help();
                process::exit(0);
            }
            "--workers" => c.workers = val().parse().unwrap_or_else(|_| die("bad --workers")),
            "--requests" => c.request_num = val().parse().unwrap_or_else(|_| die("bad --requests")),
            "--epoch-sizes" => {
                c.epoch_sizes = val()
                    .split(',')
                    .map(|n| n.parse().unwrap_or_else(|_| die("bad --epoch-sizes")))
                    .collect();
            }
            "--objs-per-req" => {
                c.obj_per_req = val().parse().unwrap_or_else(|_| die("bad --objs-per-req"))
            }
            "--obj-store-size" => {
                c.obj_store_size = val()
                    .parse()
                    .unwrap_or_else(|_| die("bad --obj-store-size"))
            }
            "--work-us" => c.work_us = val().parse().unwrap_or_else(|_| die("bad --work-us")),
            "--rounds" => c.rounds = val().parse().unwrap_or_else(|_| die("bad --rounds")),
            "--seed" => c.seed = val().parse().unwrap_or_else(|_| die("bad --seed")),
            "--dists" => {
                c.dists = val().split(',').map(parse_dist).collect();
            }
            "--rates" => {
                c.rates = val()
                    .split(',')
                    .map(|r| r.parse::<f64>().unwrap_or_else(|_| die("bad --rates")))
                    .collect();
            }
            "--lat-stride" => {
                c.lat_stride = val().parse().unwrap_or_else(|_| die("bad --lat-stride"))
            }
            "--runtimes" => {
                c.runtimes = val()
                    .split(',')
                    .map(|name| match name {
                        "verified" => Runtime::Verified,
                        "unverified" => Runtime::Unverified,
                        "verified-optimistic" => Runtime::VerifiedOptimistic,
                        "unverified-optimistic" => Runtime::UnverifiedOptimistic,
                        "block-stm" => Runtime::BlockStm,
                        _ => die(&format!("unknown runtime: {name} (see --help)")),
                    })
                    .collect();
            }
            other => die(&format!("unknown flag: {other}")),
        }
    }
    if c.workers == 0 {
        die("--workers must be > 0");
    }
    if c.obj_per_req == 0 || c.request_num == 0 {
        die("--objs-per-req and --requests must be > 0");
    }
    if c.obj_store_size < c.obj_per_req as u64 {
        die("--obj-store-size must be >= --objs-per-req");
    }
    if c.rounds == 0 {
        die("--rounds must be > 0");
    }
    if c.epoch_sizes.contains(&0) {
        die("--epoch-sizes must be > 0");
    }
    if c.rates.iter().any(|rate| !rate.is_finite() || *rate <= 0.0) {
        die("--rates must contain positive finite rates");
    }
    c
}

fn print_help() {
    println!("Verified vs unverified runtime comparison (throughput + tail latency)");
    println!();
    println!("Flags (defaults match the agreed methodology):");
    println!("  --workers <n>         Worker threads          (default 16)");
    println!("  --requests <n>        Requests per round      (default 1000000)");
    println!(
        "  --epoch-sizes <list>  Max requests per optimistic epoch or block (default 1000,10000,100000)"
    );
    println!("  --objs-per-req <n>    Objects per request     (default 10)");
    println!("  --obj-store-size <n>  Object id namespace     (default 10000000)");
    println!("  --work-us <n>         Per-task work, µs       (default 50)");
    println!("  --rounds <n>          Measured rounds         (default 1)");
    println!("  --seed <n>            Workload seed           (default 7)");
    println!("  --dists <list>        uniform,zipf-0.5,...    (default uniform,zipf-0.5,zipf-0.75,zipf-0.9)");
    println!("  --rates <list>        offered req/s (Poisson) (default 50000,100000,200000)");
    println!("  --lat-stride <n>      sample 1 in n latencies (default 100; 1 = all)");
    println!("  --runtimes <list>     verified,unverified,verified-optimistic,unverified-optimistic,block-stm");
    println!("                        (default all; verified/unverified are pessimistic)");
}

// ---------------------------------------------------------------------------
// Unverified runner — real tokio-based unverified_rt::spawn_task
// ---------------------------------------------------------------------------

/// Open-loop replay through the real tokio-based `unverified_rt::spawn_task`.
/// Symmetric with `run_round_verified`: same Poisson schedule, same calibrated
/// work, same coordinated-omission-free latency (vs scheduled arrival).
fn run_round_unverified(
    objects: usize,
    workers: usize,
    spin_iters: u64,
    lat_stride: u64,
    requests: &[Vec<(u64, u64)>],
    arrivals_ns: &[u64],
) -> RoundStats {
    let rt = tokio::runtime::Builder::new_multi_thread()
        .worker_threads(workers)
        .build()
        .unwrap();

    rt.block_on(async {
        // The controller keeps one pending handoff per touched object.
        let mut controller = VersionedDependencyController::with_capacity(objects);
        let n = requests.len();
        let stride = if lat_stride == 0 {
            1
        } else {
            lat_stride as usize
        };
        let latencies: Arc<Vec<CachePadded>> = Arc::new(
            (0..n.div_ceil(stride))
                .map(|_| CachePadded::new())
                .collect(),
        );
        let completion = Arc::new(Completion::new(n));

        let start = Instant::now();

        for (idx, request) in requests.iter().enumerate() {
            // Pace this submission to the Poisson arrival schedule.
            spin_until(start, arrivals_ns[idx]);
            let sched = arrivals_ns[idx];

            let obj_versions: Vec<(ObjId, SeqNum)> = request
                .iter()
                .map(|(o, s)| (ObjId::new(*o), SeqNum::new(*s)))
                .collect();
            let tid = controller.next_task_id();
            // Sampled latency: only every `stride`-th task records.
            let lat = if idx % stride == 0 {
                Some((latencies.clone(), idx / stride))
            } else {
                None
            };
            let completion_body = completion.clone();
            // Like the verified runner, wait on a counter so the timer excludes awaiting every handle.
            drop(spawn_task(
                &mut controller,
                obj_versions,
                tid,
                move || async move {
                    calibrated_work(spin_iters);
                    if let Some((lat, slot)) = lat {
                        let done = start.elapsed().as_nanos() as u64;
                        lat[slot].store(done.saturating_sub(sched));
                    }
                    completion_body.complete_one();
                },
            ));
        }

        completion.wait();
        let wall = start.elapsed();
        let latencies_ns: Vec<u64> = latencies.iter().map(|a| a.load()).collect();
        summarize(latencies_ns, n, wall)
    })
}

// ---------------------------------------------------------------------------
// Reporting
// ---------------------------------------------------------------------------

fn print_table_header() {
    println!(
        "  {:<22} {:>7} {:>12} {:>9} {:>9} {:>9} {:>9} {:>10} {:>10}",
        "runtime", "epoch", "thrpt/s", "mean", "p50", "p90", "p99", "p99.9", "max"
    );
    println!(
        "  {:<22} {:>7} {:>12} {:>9} {:>9} {:>9} {:>9} {:>10} {:>10}",
        "", "(req)", "(req/s)", "(µs)", "(µs)", "(µs)", "(µs)", "(µs)", "(µs)"
    );
}

fn print_row(label: &str, epoch_size: Option<usize>, s: &RoundStats) {
    let epoch = epoch_size.map_or("-".to_string(), |n| n.to_string());
    println!(
        "  {:<22} {:>7} {:>12.0} {:>9.1} {:>9.1} {:>9.1} {:>9.1} {:>10.1} {:>10.1}",
        label, epoch, s.throughput, s.mean_us, s.p50_us, s.p90_us, s.p99_us, s.p999_us, s.max_us
    );
}

// ---------------------------------------------------------------------------
// Main
// ---------------------------------------------------------------------------

fn main() {
    let cfg = parse_config();
    // Epoch size does not affect pessimistic runtimes, so they run once.
    let mut runs: Vec<(Runtime, Option<usize>)> = cfg
        .runtimes
        .iter()
        .filter(|runtime| !runtime.optimistic())
        .map(|&runtime| (runtime, None))
        .collect();
    for &epoch_size in &cfg.epoch_sizes {
        runs.extend(
            cfg.runtimes
                .iter()
                .filter(|runtime| runtime.optimistic())
                .map(|&runtime| (runtime, Some(epoch_size))),
        );
    }

    println!("=== Verified vs Unverified runtime comparison ===");
    println!(
        "workers={} requests={} epoch-sizes={:?} objs/req={} obj-pool={} work={}µs rounds={} seed={}",
        cfg.workers,
        cfg.request_num,
        cfg.epoch_sizes,
        cfg.obj_per_req,
        cfg.obj_store_size,
        cfg.work_us,
        cfg.rounds,
        cfg.seed
    );

    // Calibrate the spin loop to the requested per-task work duration.
    let target = Duration::from_micros(cfg.work_us);
    print!("Calibrating spin for {}µs work... ", cfg.work_us);
    let spin_iters = calibrate_spin_iters(target);
    let achieved = measure_work(spin_iters, 9);
    println!(
        "{} iters ≈ {:.2}µs",
        spin_iters,
        achieved.as_nanos() as f64 / 1000.0
    );
    println!();

    let params = |seed: u64| WorkloadParams {
        obj_store_size: cfg.obj_store_size,
        request_num: cfg.request_num,
        obj_per_req: cfg.obj_per_req,
        seed,
    };

    for dist in &cfg.dists {
        let workload = generate_workload(*dist, &params(cfg.seed));
        println!(
            "════ distribution: {}  (touched objs={}, longest dep-chain={} tasks, chain floor ≳ {:.1}ms) ════",
            dist.label(),
            workload.touched_objs.len(),
            workload.max_chain,
            workload.max_chain as f64 * cfg.work_us as f64 / 1000.0
        );

        for &rate in &cfg.rates {
            let arrivals = poisson_arrivals(rate, cfg.request_num, cfg.seed);
            println!(
                "  offered load λ = {:.0} req/s  (≈ {:.1}s of arrivals)",
                rate,
                cfg.request_num as f64 / rate
            );
            print_table_header();

            for &(runtime, epoch_size) in &runs {
                let mut rounds = Vec::with_capacity(cfg.rounds);
                for _ in 0..cfg.rounds {
                    let stats = match runtime {
                        Runtime::Verified => {
                            let (latencies_ns, wall_ns, _) = run_round_verified(
                                cfg.workers,
                                spin_iters,
                                cfg.lat_stride,
                                &workload.touched_objs,
                                &workload.requests,
                                &arrivals,
                                |_| |_: &mut Reader<u64>| Vec::new(),
                            );
                            summarize(
                                latencies_ns,
                                workload.requests.len(),
                                Duration::from_nanos(wall_ns),
                            )
                        }
                        Runtime::Unverified => run_round_unverified(
                            workload.touched_objs.len(),
                            cfg.workers,
                            spin_iters,
                            cfg.lat_stride,
                            &workload.requests,
                            &arrivals,
                        ),
                        Runtime::VerifiedOptimistic => run_round_verified_optimistic(
                            workload.touched_objs.len(),
                            cfg.workers,
                            spin_iters,
                            cfg.lat_stride,
                            epoch_size.unwrap(),
                            &workload.requests,
                            &arrivals,
                        ),
                        Runtime::UnverifiedOptimistic => run_round_unverified_optimistic(
                            workload.touched_objs.len(),
                            cfg.workers,
                            spin_iters,
                            cfg.lat_stride,
                            epoch_size.unwrap(),
                            &workload.requests,
                            &arrivals,
                        ),
                        Runtime::BlockStm => run_round_block_stm(
                            workload.touched_objs.len(),
                            cfg.workers,
                            spin_iters,
                            cfg.lat_stride,
                            epoch_size.unwrap(),
                            &workload.requests,
                            &arrivals,
                        ),
                    };
                    rounds.push(stats);
                }
                print_row(runtime.label(), epoch_size, &median_stats(&rounds));
            }
            println!();
        }
    }
}
