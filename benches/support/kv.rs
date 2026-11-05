//! Runs one u64 key-value transaction body over every runtime and checks the
//! final store and each output against the sequential reference.
use std::convert::Infallible;
use std::num::NonZeroUsize;
use std::sync::atomic::{AtomicU64, Ordering};
use std::sync::Arc;
use std::time::Duration;

use super::optimistic::{run_epochs, run_verified_epochs};
use super::runner::run_round_verified;
use super::workload::{
    calibrate_spin_iters, calibrated_work, die, median_stats, poisson_arrivals, summarize,
    RoundStats, INITIAL_VERSION,
};
use crate::framework::store::TaskStore;
use crate::framework::types::ObjId;
use crate::verified_optimistic_rt::{InMemoryOptimisticStore, ReadView};
use crate::verified_rt::InMemoryStore;
use deterv::unverified_rt::block_stm::{
    executor_fn, AttemptResult, BlockStmReadView, BlockStmRuntime,
};
use deterv::unverified_rt::{CommitStore as BlockStore, ObjId as BlockObj, TaskID};

/// Human-readable output, on stderr in CSV mode.
macro_rules! say {
    ($csv:expr) => { say!($csv, "") };
    ($csv:expr, $($t:tt)*) => { if $csv { eprintln!($($t)*) } else { println!($($t)*) } };
}

#[derive(Clone, Copy)]
pub enum Runtime {
    Verified,
    VerifiedOptimistic,
    BlockStm,
}

impl Runtime {
    pub const ALL: [Runtime; 3] = [Self::Verified, Self::VerifiedOptimistic, Self::BlockStm];

    pub fn label(self) -> &'static str {
        match self {
            Self::Verified => "verified",
            Self::VerifiedOptimistic => "verified-optimistic",
            Self::BlockStm => "block-stm",
        }
    }

    pub fn parse(name: &str) -> Self {
        Self::ALL
            .into_iter()
            .find(|r| r.label() == name)
            .unwrap_or_else(|| die(&format!("unknown runtime: {name} (see --help)")))
    }
}

pub fn num<T: std::str::FromStr>(s: &str, flag: &str) -> T {
    s.parse()
        .unwrap_or_else(|_| die(&format!("bad {flag}: {s}")))
}

pub fn list<T: std::str::FromStr>(s: &str, flag: &str) -> Vec<T> {
    s.split(',').map(|x| num(x, flag)).collect()
}

/// Flags every key-value benchmark shares.
pub struct Common {
    pub workers: usize,
    pub request_num: usize,
    pub work_us: u64,
    pub rounds: usize,
    pub seed: u64,
    pub rates: Vec<f64>,
    pub epoch_sizes: Vec<usize>,
    pub runtimes: Vec<Runtime>,
    pub lat_stride: u64,
    pub csv: bool,
}

impl Common {
    pub fn new(request_num: usize) -> Self {
        Common {
            workers: 16,
            request_num,
            work_us: 10,
            rounds: 1,
            seed: 7,
            rates: vec![10_000_000.0],
            epoch_sizes: vec![1_000, 10_000],
            runtimes: Runtime::ALL.to_vec(),
            lat_stride: 100,
            csv: false,
        }
    }

    /// Parses the command line: shared flags here, the rest by `own`, which
    /// returns false for an unknown flag. `help` heads the --help text.
    pub fn parse(&mut self, help: &str, mut own: impl FnMut(&str, &str) -> bool) {
        let mut args = std::env::args().skip(1);
        while let Some(flag) = args.next() {
            if flag == "--csv" {
                self.csv = true;
                continue;
            }
            if flag == "-h" || flag == "--help" {
                println!("{help}");
                println!(
                    "  --workers <n>            Worker threads                   (default 16)"
                );
                println!(
                    "  --requests <n>           Transactions per round           (default {})",
                    self.request_num
                );
                println!(
                    "  --work-us <n>            Per-task work, µs                (default 10)"
                );
                println!("  --rounds <n>             Measured rounds (median)         (default 1)");
                println!("  --seed <n>               Workload seed                    (default 7)");
                println!("  --rates <list>           Offered req/s (Poisson)          (default 10000000)");
                println!("  --epoch-sizes <list>     Optimistic epoch/block sizes     (default 1000,10000)");
                println!("  --runtimes <list>        verified,verified-optimistic,block-stm");
                println!(
                    "  --lat-stride <n>         Sample 1 in n latencies          (default 100)"
                );
                println!("  --csv                    CSV rows on stdout, the rest on stderr");
                std::process::exit(0);
            }
            let v = args
                .next()
                .unwrap_or_else(|| die(&format!("missing value for {flag}")));
            match flag.as_str() {
                "--workers" => self.workers = num(&v, &flag),
                "--requests" => self.request_num = num(&v, &flag),
                "--work-us" => self.work_us = num(&v, &flag),
                "--rounds" => self.rounds = num(&v, &flag),
                "--seed" => self.seed = num(&v, &flag),
                "--rates" => self.rates = list(&v, &flag),
                "--epoch-sizes" => self.epoch_sizes = list(&v, &flag),
                "--lat-stride" => self.lat_stride = num(&v, &flag),
                "--runtimes" => self.runtimes = v.split(',').map(Runtime::parse).collect(),
                _ if own(&flag, &v) => {}
                other => die(&format!("unknown flag: {other}")),
            }
        }
        if self.workers == 0 || self.request_num == 0 || self.rounds == 0 {
            die("--workers, --requests and --rounds must be > 0");
        }
        if self.epoch_sizes.contains(&0) {
            die("--epoch-sizes must be > 0");
        }
        if self.rates.iter().any(|r| !r.is_finite() || *r <= 0.0) {
            die("--rates must contain positive finite rates");
        }
    }

    /// The CSV header, with the workload's `columns` between epoch and rate.
    pub fn csv_header(&self, columns: &str) {
        if self.csv {
            println!("runtime,epoch,{columns},rate,throughput,mean_us,p50_us,p99_us,p999_us,reexec_per_txn");
        }
    }
}

/// Runs every runtime at every rate over one workload; CSV rows carry `columns`.
pub fn sweep<Q, E>(c: &Common, replay: &Replay<Q>, columns: &str, exec: E)
where
    Q: Clone + Send + Sync + 'static,
    E: Fn(&Q, &mut dyn FnMut(u64) -> u64) -> (u64, Vec<(u64, u64)>) + Copy + Send + Sync + 'static,
{
    let spin_iters = calibrate_spin_iters(Duration::from_micros(c.work_us));
    let mut runs = Vec::new();
    for &runtime in &c.runtimes {
        match runtime {
            Runtime::Verified => runs.push((runtime, None)),
            _ => runs.extend(c.epoch_sizes.iter().map(|&e| (runtime, Some(e)))),
        }
    }
    for &rate in &c.rates {
        let arrivals = poisson_arrivals(rate, replay.txns.len(), c.seed);
        say!(c.csv, "  offered load λ = {rate:.0} req/s");
        say!(
            c.csv,
            "  {:<22} {:>7} {:>12} {:>9} {:>9} {:>9} {:>10} {:>8}",
            "runtime",
            "epoch",
            "thrpt/s",
            "mean µs",
            "p50 µs",
            "p99 µs",
            "p99.9 µs",
            "reexec"
        );
        for &(runtime, epoch) in &runs {
            let (rounds, reexec): (Vec<_>, Vec<_>) = (0..c.rounds)
                .map(|_| {
                    run_round(
                        c,
                        runtime,
                        epoch.unwrap_or(0),
                        spin_iters,
                        replay,
                        &arrivals,
                        exec,
                    )
                })
                .unzip();
            let s = median_stats(&rounds);
            let reexec = reexec.iter().sum::<f64>() / reexec.len() as f64;
            let epoch = epoch.map_or("-".to_string(), |e| e.to_string());
            say!(
                c.csv,
                "  {:<22} {:>7} {:>12.0} {:>9.1} {:>9.1} {:>9.1} {:>10.1} {:>8.4}",
                runtime.label(),
                epoch,
                s.throughput,
                s.mean_us,
                s.p50_us,
                s.p99_us,
                s.p999_us,
                reexec
            );
            if c.csv {
                println!(
                    "{},{epoch},{columns},{rate:.0},{:.0},{:.1},{:.1},{:.1},{:.1},{reexec:.4}",
                    runtime.label(),
                    s.throughput,
                    s.mean_us,
                    s.p50_us,
                    s.p99_us,
                    s.p999_us
                );
            }
        }
        say!(c.csv);
    }
}

/// Pessimistic access sets, each declared object at its version in input order.
pub fn declare(
    footprints: impl IntoIterator<Item = Vec<u64>>,
    objects: usize,
) -> Vec<Vec<(u64, u64)>> {
    let mut versions = vec![INITIAL_VERSION; objects];
    footprints
        .into_iter()
        .map(|f| {
            f.into_iter()
                .map(|o| {
                    let v = &mut versions[o as usize];
                    *v += 1;
                    (o, *v - 1)
                })
                .collect()
        })
        .collect()
}

fn to_obj(writes: Vec<(u64, u64)>) -> Vec<(ObjId, u64)> {
    writes
        .into_iter()
        .map(|(id, v)| (ObjId { id }, v))
        .collect()
}

fn check(
    label: &str,
    replay: &Replay<impl Sized>,
    outputs: &[u64],
    read: impl Fn(u64) -> Option<u64>,
) {
    assert_eq!(
        outputs, replay.outputs,
        "{label}: outputs diverged from the sequential reference"
    );
    for (o, &want) in replay.reference.iter().enumerate() {
        let got = read(o as u64).unwrap_or(replay.initial[o]);
        assert_eq!(
            got, want,
            "{label}: object {o} diverged from the sequential reference"
        );
    }
}

// Task body calls; those beyond one per transaction are re-executions.
static CALLS: AtomicU64 = AtomicU64::new(0);

/// A round's input: transactions, their pessimistic access sets, the
/// sequential reference outputs and store, and the initial store that every
/// runtime's absent objects read as.
pub struct Replay<'a, Q> {
    pub txns: &'a [Q],
    pub requests: &'a Vec<Vec<(u64, u64)>>,
    pub outputs: &'a [u64],
    pub reference: &'a [u64],
    pub initial: &'static [u64],
}

/// One round of `exec` on `runtime`; returns stats and re-executions per transaction.
fn run_round<Q, E>(
    c: &Common,
    runtime: Runtime,
    epoch: usize,
    spin_iters: u64,
    replay: &Replay<Q>,
    arrivals: &Vec<u64>,
    exec: E,
) -> (RoundStats, f64)
where
    Q: Clone + Send + Sync + 'static,
    E: Fn(&Q, &mut dyn FnMut(u64) -> u64) -> (u64, Vec<(u64, u64)>) + Copy + Send + Sync + 'static,
{
    let Replay {
        txns,
        requests,
        reference,
        initial,
        ..
    } = *replay;
    let n = txns.len();
    let label = runtime.label();
    match runtime {
        Runtime::Verified => {
            let objects = (0..reference.len() as u64).collect();
            // Each task runs once, so it records its output in place.
            let outputs: Arc<Vec<AtomicU64>> =
                Arc::new((0..n).map(|_| AtomicU64::new(0)).collect());
            let (latencies, wall_ns, store) = run_round_verified(
                c.workers,
                spin_iters,
                c.lat_stride,
                &objects,
                requests,
                arrivals,
                |i| {
                    let (txn, outputs) = (txns[i].clone(), outputs.clone());
                    move |store: &TaskStore<InMemoryStore<u64>>| {
                        let (out, writes) = exec(&txn, &mut |id| {
                            store.read(&ObjId { id }).unwrap_or(initial[id as usize])
                        });
                        outputs[i].store(out, Ordering::Relaxed);
                        to_obj(writes)
                    }
                },
            );
            let outputs: Vec<u64> = outputs.iter().map(|o| o.load(Ordering::Relaxed)).collect();
            check(label, replay, &outputs, |id| store.read(&ObjId { id }));
            (summarize(latencies, n, Duration::from_nanos(wall_ns)), 0.0)
        }
        Runtime::VerifiedOptimistic => {
            CALLS.store(0, Ordering::Relaxed);
            let (stats, store, outputs) = run_verified_epochs(
                InMemoryOptimisticStore::with_capacity(reference.len()),
                c.workers,
                c.lat_stride,
                epoch,
                txns,
                arrivals,
                |txn| {
                    let txn = txn.clone();
                    move |view: &mut ReadView<InMemoryOptimisticStore<u64>>| {
                        CALLS.fetch_add(1, Ordering::Relaxed);
                        let (out, writes) = exec(&txn, &mut |id| {
                            view.get(ObjId { id }).unwrap_or(initial[id as usize])
                        });
                        calibrated_work(spin_iters);
                        (out, to_obj(writes))
                    }
                },
            );
            check(label, replay, &outputs, |id| store.read(&ObjId { id }));
            (stats, CALLS.load(Ordering::Relaxed) as f64 / n as f64 - 1.0)
        }
        Runtime::BlockStm => {
            let mut rt = BlockStmRuntime::new(
                InMemoryOptimisticStore::with_capacity(reference.len()),
                NonZeroUsize::new(c.workers).unwrap(),
                || {
                    executor_fn(
                        move |txn: &Q,
                              view: &mut BlockStmReadView<'_, InMemoryOptimisticStore<u64>>|
                              -> AttemptResult<u64, u64, Infallible> {
                            // Stop reading once a read waits on an earlier writer.
                            let mut halted = None;
                            let (out, writes) = exec(txn, &mut |id| {
                                if halted.is_some() {
                                    return initial[id as usize];
                                }
                                view.get(BlockObj { id })
                                    .unwrap_or_else(|e| {
                                        halted = Some(e);
                                        None
                                    })
                                    .unwrap_or(initial[id as usize])
                            });
                            if let Some(e) = halted {
                                return Err(e.into());
                            }
                            calibrated_work(spin_iters);
                            let writes = writes.into_iter().map(|(id, v)| (BlockObj { id }, v));
                            Ok((out, writes.collect()))
                        },
                    )
                },
            );
            let (mut executions, mut outputs) = (0, Vec::with_capacity(n));
            let stats = run_epochs(
                c.lat_stride,
                epoch,
                txns,
                arrivals,
                |txns| {
                    txns.iter()
                        .cloned()
                        .enumerate()
                        .map(|(i, t)| (i as TaskID, t))
                        .collect()
                },
                |block| {
                    let out = rt.run_block(block).expect("block-stm block failed");
                    executions += out.stats.executions;
                    outputs.extend(out.results);
                },
            );
            check(label, replay, &outputs, |id| {
                rt.store().store_read(&BlockObj { id })
            });
            (stats, executions as f64 / n as f64 - 1.0)
        }
    }
}
