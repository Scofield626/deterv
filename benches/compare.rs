//! Faithful head-to-head benchmark: the REAL verified runtime vs the REAL
//! tokio-based unverified runtime, replayed over the SAME pre-generated
//! workload, with calibrated per-task work and tail-latency capture.
//!
//! Both runtimes live in one binary (the unverified runtime is pulled in as an
//! external module so Verus does not try to verify tokio). Compiled via
//! `scripts/verus-compare.sh`.
//!
//! Methodology mirrors tokio-boc: pre-generated replayable request stream,
//! calibrated spin emulating real work, per-task latency, throughput.
#[path = "../framework/mod.rs"]
pub mod framework;
#[path = "../tests/support/runtime.rs"]
mod runtime;
#[path = "../verified_rt/mod.rs"]
pub mod verified_rt;

#[path = "support/runner.rs"]
mod runner;
#[path = "support/workload.rs"]
mod workload;

#[verifier::external]
#[path = "../unverified_rt/mod.rs"]
pub mod unverified_rt;

use std::env;
use std::fs::File;
use std::io::Write;
use std::process;
use std::sync::Arc;
use std::time::{Duration, Instant};

use runner::run_round_verified;
use workload::{
    calibrate_spin_iters, calibrated_work, generate_workload, measure_work, median_stats,
    poisson_arrivals, spin_until, summarize, CachePadded, Dist, RoundStats, WorkloadParams,
};

use unverified_rt::{spawn_task, ObjId, SeqNum, VersionedDependencyController};

// ---------------------------------------------------------------------------
// Config
// ---------------------------------------------------------------------------

struct Config {
    workers: usize,
    request_num: usize,
    obj_per_req: usize,
    obj_store_size: u64,
    work_us: u64,
    rounds: usize,
    warmups: usize,
    csv: Option<String>,
    spin_iters: Option<u64>,
    seed: u64,
    dists: Vec<Dist>,
    /// Open-loop offered rates (requests/sec). Each runtime is replayed at
    /// each of these fixed Poisson rates.
    rates: Vec<f64>,
    /// Latency is sampled: record 1 in every `lat_stride` tasks (1 = all).
    lat_stride: u64,
    run_verified: bool,
    run_unverified: bool,
}

impl Config {
    fn default() -> Self {
        Self {
            workers: 16,
            request_num: 1_000_000,
            obj_per_req: 10,
            obj_store_size: 10_000_000,
            work_us: 50,
            rounds: 1,
            warmups: 0,
            csv: None,
            spin_iters: None,
            seed: 7,
            dists: vec![
                Dist::Uniform,
                Dist::Zipf(0.5),
                Dist::Zipf(0.75),
                Dist::Zipf(0.9),
            ],
            rates: vec![50_000.0, 100_000.0, 200_000.0],
            lat_stride: 100,
            run_verified: true,
            run_unverified: true,
        }
    }
}

fn die(msg: &str) -> ! {
    eprintln!("{msg}");
    process::exit(2);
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
            "--warmups" => c.warmups = val().parse().unwrap_or_else(|_| die("bad --warmups")),
            "--csv" => c.csv = Some(val()),
            "--spin-iters" => {
                c.spin_iters = Some(val().parse().unwrap_or_else(|_| die("bad --spin-iters")))
            }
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
                let v = val();
                c.run_verified = v.split(',').any(|r| r == "verified");
                c.run_unverified = v.split(',').any(|r| r == "unverified");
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
    if c.rounds == 0 || c.rounds.checked_add(c.warmups).is_none() {
        die("--rounds must be positive and rounds + warmups must fit usize");
    }
    if c.rates.iter().any(|rate| !rate.is_finite() || *rate <= 0.0) {
        die("--rates must contain positive finite rates");
    }
    if !c.run_verified && !c.run_unverified {
        die("--runtimes must select at least one runtime");
    }
    c
}

fn print_help() {
    println!("Verified vs unverified runtime comparison (throughput + tail latency)");
    println!();
    println!("Flags (defaults match the agreed methodology):");
    println!("  --workers <n>         Worker threads          (default 16)");
    println!("  --requests <n>        Requests per round      (default 1000000)");
    println!("  --objs-per-req <n>    Objects per request     (default 10)");
    println!("  --obj-store-size <n>  Object id namespace     (default 10000000)");
    println!("  --work-us <n>         Per-task work, µs       (default 50)");
    println!("  --rounds <n>          Measured rounds         (default 1)");
    println!("  --warmups <n>        Discarded round pairs  (default 0)");
    println!("  --csv <path>         Write each measured round as CSV");
    println!("  --spin-iters <n>     Reuse a previous work calibration");
    println!("  --seed <n>            Workload seed           (default 7)");
    println!("  --dists <list>        uniform,zipf-0.5,...    (default uniform,zipf-0.5,zipf-0.75,zipf-0.9)");
    println!("  --rates <list>        offered req/s (Poisson) (default 50000,100000,200000)");
    println!("  --lat-stride <n>      sample 1 in n latencies (default 100; 1 = all)");
    println!("  --runtimes <list>     verified,unverified     (default both)");
}

// ---------------------------------------------------------------------------
// Unverified runner — real tokio-based unverified_rt::spawn_task
// ---------------------------------------------------------------------------

/// Open-loop replay through the real tokio-based `unverified_rt::spawn_task`.
/// Symmetric with `run_round_verified`: same Poisson schedule, same calibrated
/// work, same coordinated-omission-free latency (vs scheduled arrival).
fn run_round_unverified(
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

    let controller = Arc::new(VersionedDependencyController::new());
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
    let mut handles = Vec::with_capacity(n);

    let start = Instant::now();

    rt.block_on(async {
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
            let h = spawn_task(controller.clone(), obj_versions, tid, move || async move {
                calibrated_work(spin_iters);
                if let Some((lat, slot)) = lat {
                    let done = start.elapsed().as_nanos() as u64;
                    lat[slot].store(done.saturating_sub(sched));
                }
            });
            handles.push(h);
        }

        for h in handles {
            h.await.unwrap();
        }
    });
    // Match the verified runner: include worker shutdown after all tasks finish.
    drop(rt);
    let wall = start.elapsed();
    let latencies_ns: Vec<u64> = latencies.iter().map(|a| a.load()).collect();
    summarize(latencies_ns, n, wall)
}

// ---------------------------------------------------------------------------
// Reporting
// ---------------------------------------------------------------------------

fn print_table_header() {
    println!(
        "  {:<11} {:>12} {:>9} {:>9} {:>9} {:>9} {:>10} {:>10}",
        "runtime", "thrpt/s", "mean", "p50", "p90", "p99", "p99.9", "max"
    );
    println!(
        "  {:<11} {:>12} {:>9} {:>9} {:>9} {:>9} {:>10} {:>10}",
        "", "(req/s)", "(µs)", "(µs)", "(µs)", "(µs)", "(µs)", "(µs)"
    );
}

fn print_row(label: &str, s: &RoundStats) {
    println!(
        "  {:<11} {:>12.0} {:>9.1} {:>9.1} {:>9.1} {:>9.1} {:>10.1} {:>10.1}",
        label, s.throughput, s.mean_us, s.p50_us, s.p90_us, s.p99_us, s.p999_us, s.max_us
    );
}

// ---------------------------------------------------------------------------
// Main
// ---------------------------------------------------------------------------

fn main() {
    let cfg = parse_config();

    println!("=== Verified vs Unverified runtime comparison ===");
    println!(
        "workers={} requests={} objs/req={} obj-pool={} work={}µs rounds={} seed={}",
        cfg.workers,
        cfg.request_num,
        cfg.obj_per_req,
        cfg.obj_store_size,
        cfg.work_us,
        cfg.rounds,
        cfg.seed
    );

    // Calibrate the spin loop to the requested per-task work duration.
    let target = Duration::from_micros(cfg.work_us);
    print!("Calibrating spin for {}µs work... ", cfg.work_us);
    let spin_iters = cfg
        .spin_iters
        .unwrap_or_else(|| calibrate_spin_iters(target));
    let achieved = measure_work(spin_iters, 9);
    println!(
        "{} iters ≈ {:.2}µs",
        spin_iters,
        achieved.as_nanos() as f64 / 1000.0
    );
    println!();

    let mut csv = cfg.csv.as_ref().map(|path| {
        let mut file = File::create(path).unwrap_or_else(|e| die(&format!("{path}: {e}")));
        writeln!(
            file,
            "distribution,rate,round,runtime,spin_iters,measured_work_us,throughput,p99_us"
        )
        .unwrap();
        file
    });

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

            let mut verified = Vec::with_capacity(cfg.rounds);
            let mut unverified = Vec::with_capacity(cfg.rounds);
            for round in 0..cfg.warmups + cfg.rounds {
                // Alternate the first runtime in measured pairs to limit order bias.
                let order = if round.saturating_sub(cfg.warmups) % 2 == 0 {
                    [true, false]
                } else {
                    [false, true]
                };
                for is_verified in order {
                    if (is_verified && !cfg.run_verified) || (!is_verified && !cfg.run_unverified) {
                        continue;
                    }
                    let stats = if is_verified {
                        let (latencies, wall_ns) = run_round_verified(
                            cfg.workers,
                            spin_iters,
                            cfg.lat_stride,
                            &workload.touched_objs,
                            &workload.requests,
                            &arrivals,
                        );
                        summarize(
                            latencies,
                            workload.requests.len(),
                            Duration::from_nanos(wall_ns),
                        )
                    } else {
                        run_round_unverified(
                            cfg.workers,
                            spin_iters,
                            cfg.lat_stride,
                            &workload.requests,
                            &arrivals,
                        )
                    };
                    if round < cfg.warmups {
                        continue;
                    }
                    let label = if is_verified {
                        "verified"
                    } else {
                        "unverified"
                    };
                    if let Some(file) = csv.as_mut() {
                        writeln!(
                            file,
                            "{},{},{},{},{},{:.6},{:.6},{:.6}",
                            dist.label(),
                            rate,
                            round - cfg.warmups + 1,
                            label,
                            spin_iters,
                            measure_work(spin_iters, 9).as_secs_f64() * 1e6,
                            stats.throughput,
                            stats.p99_us,
                        )
                        .unwrap();
                    }
                    if is_verified {
                        verified.push(stats);
                    } else {
                        unverified.push(stats);
                    }
                }
            }
            if cfg.run_verified {
                print_row("verified", &median_stats(&verified));
            }
            if cfg.run_unverified {
                print_row("unverified", &median_stats(&unverified));
            }
            println!();
        }
    }
}
