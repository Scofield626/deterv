//! Shared, runtime-agnostic benchmark support: calibrated spin, distribution
//! aware workload generation (uniform + Zipfian), and latency percentiles.
//!
//! This module is plain Rust (no `verus!` blocks) so it compiles unchanged in
//! the throughput and comparison binaries. It is consumed by the synchronous
//! runner (`runner.rs`) and the Tokio runner in `compare.rs`.
use std::collections::HashSet;
use std::sync::atomic::{AtomicU64, AtomicUsize, Ordering};
use std::sync::{Condvar, Mutex};
use std::time::{Duration, Instant};

pub const INITIAL_VERSION: u64 = 2;

// ---------------------------------------------------------------------------
// Completion barrier — count N task bodies down to zero with a single wakeup
// ---------------------------------------------------------------------------

/// Shared "all tasks done" barrier.
///
/// Replaces the per-task `crossbeam::bounded(1)` result channel that
/// `TrustedPool::submit` allocates: instead of N channels + N `recv`s, each
/// completing task body does one atomic decrement, and the *last* one performs
/// a single condvar wakeup. The dispatcher therefore allocates nothing per
/// task and retains no per-task handle.
///
/// Worker-side cost is one `fetch_sub` on a shared atomic — off the (serial)
/// dispatch critical path, where there is spare capacity.
pub struct Completion {
    remaining: AtomicUsize,
    done: Mutex<bool>,
    cvar: Condvar,
}

impl Completion {
    /// Expect `n` calls to [`complete_one`](Self::complete_one). If `n == 0`
    /// the barrier starts already-signaled so [`wait`](Self::wait) won't block.
    pub fn new(n: usize) -> Self {
        Self {
            remaining: AtomicUsize::new(n),
            done: Mutex::new(n == 0),
            cvar: Condvar::new(),
        }
    }

    /// Record one finished task body. The last finisher wakes the waiter.
    #[inline]
    pub fn complete_one(&self) {
        if self.remaining.fetch_sub(1, Ordering::AcqRel) == 1 {
            let mut g = self.done.lock().unwrap();
            *g = true;
            self.cvar.notify_all();
        }
    }

    /// Block until all `n` tasks have completed.
    pub fn wait(&self) {
        let mut g = self.done.lock().unwrap();
        while !*g {
            g = self.cvar.wait(g).unwrap();
        }
    }
}

/// A 64-byte-aligned atomic so sampled latency slots never share a cache line
/// (avoids false sharing between workers writing nearby samples).
#[repr(align(64))]
pub struct CachePadded {
    v: AtomicU64,
}

impl CachePadded {
    #[inline]
    pub fn new() -> Self {
        Self {
            v: AtomicU64::new(0),
        }
    }
    #[inline]
    pub fn store(&self, x: u64) {
        self.v.store(x, Ordering::Relaxed);
    }
    #[inline]
    pub fn load(&self) -> u64 {
        self.v.load(Ordering::Relaxed)
    }
}

// ---------------------------------------------------------------------------
// Deterministic RNG (LCG) — same stream regardless of runtime under test
// ---------------------------------------------------------------------------

pub struct Lcg {
    state: u64,
}

impl Lcg {
    pub fn new(seed: u64) -> Self {
        Self { state: seed }
    }

    pub fn next_u64(&mut self) -> u64 {
        self.state = self
            .state
            .wrapping_mul(6364136223846793005)
            .wrapping_add(1442695040888963407);
        self.state
    }

    /// Uniform double in [0, 1).
    pub fn next_f64(&mut self) -> f64 {
        // Top 53 bits → uniform in [0,1).
        (self.next_u64() >> 11) as f64 / (1u64 << 53) as f64
    }

    pub fn gen_range(&mut self, upper: u64) -> u64 {
        self.next_u64() % upper
    }
}

// ---------------------------------------------------------------------------
// Calibrated spin — map a wall-clock target to a spin_loop() iteration count
// ---------------------------------------------------------------------------

#[inline(always)]
pub fn calibrated_work(iterations: u64) {
    for _ in 0..iterations {
        std::hint::spin_loop();
    }
}

fn time_iters(iterations: u64) -> Duration {
    let start = Instant::now();
    calibrated_work(iterations);
    start.elapsed()
}

/// Find a spin_loop() iteration count whose runtime is closest to `target`.
///
/// Measures a few candidate counts, fits a linear ns-per-iteration rate from
/// the median, and verifies. Returns the calibrated iteration count.
pub fn calibrate_spin_iters(target: Duration) -> u64 {
    if target.is_zero() {
        return 0;
    }
    // Warm up to settle CPU frequency scaling.
    for _ in 0..3 {
        let _ = time_iters(1_000_000);
    }

    // Probe a fixed batch and derive ns/iter from the median of several runs.
    const PROBE: u64 = 1_000_000;
    let mut rates: Vec<f64> = Vec::with_capacity(7);
    for _ in 0..7 {
        let ns = time_iters(PROBE).as_nanos() as f64;
        rates.push(ns / PROBE as f64);
    }
    rates.sort_by(|a, b| a.partial_cmp(b).unwrap());
    let ns_per_iter = rates[rates.len() / 2].max(f64::MIN_POSITIVE);

    let mut iters = (target.as_nanos() as f64 / ns_per_iter).round() as u64;
    if iters == 0 {
        iters = 1;
    }

    // One correction pass against a direct measurement.
    let measured = time_iters(iters).as_nanos() as f64;
    if measured > 0.0 {
        let scale = target.as_nanos() as f64 / measured;
        iters = ((iters as f64) * scale).round().max(1.0) as u64;
    }
    iters
}

/// Verify a calibration by measuring the achieved per-call duration.
pub fn measure_work(iters: u64, samples: u64) -> Duration {
    let mut best = Duration::MAX;
    for _ in 0..samples {
        let d = time_iters(iters);
        if d < best {
            best = d;
        }
    }
    best
}

// ---------------------------------------------------------------------------
// Object access distributions
// ---------------------------------------------------------------------------

#[derive(Clone, Copy, Debug, PartialEq)]
pub enum Dist {
    Uniform,
    /// Zipfian skew parameter theta in (0, 1). Larger = more skewed.
    Zipf(f64),
}

impl Dist {
    pub fn label(&self) -> String {
        match self {
            Dist::Uniform => "uniform".to_string(),
            Dist::Zipf(theta) => format!("zipf-{theta:.2}"),
        }
    }
}

impl std::str::FromStr for Dist {
    type Err = &'static str;

    fn from_str(s: &str) -> Result<Self, Self::Err> {
        if s == "uniform" {
            return Ok(Self::Uniform);
        }
        if let Some(theta) = s.strip_prefix("zipf-").and_then(|s| s.parse::<f64>().ok()) {
            if theta > 0.0 && theta < 1.0 {
                return Ok(Self::Zipf(theta));
            }
        }
        Err("use uniform or zipf-<theta>, with 0 < theta < 1")
    }
}

/// YCSB-style Zipfian generator over ids [0, n).
struct Zipf {
    n: f64,
    theta: f64,
    alpha: f64,
    zetan: f64,
    eta: f64,
}

impl Zipf {
    fn zeta(n: u64, theta: f64) -> f64 {
        let mut sum = 0.0f64;
        for i in 1..=n {
            sum += 1.0 / (i as f64).powf(theta);
        }
        sum
    }

    fn new(n: u64, theta: f64) -> Self {
        let zetan = Self::zeta(n, theta);
        let zeta2 = Self::zeta(2, theta);
        let alpha = 1.0 / (1.0 - theta);
        let eta = (1.0 - (2.0 / n as f64).powf(1.0 - theta)) / (1.0 - zeta2 / zetan);
        Self {
            n: n as f64,
            theta,
            alpha,
            zetan,
            eta,
        }
    }

    /// Sample an id in [0, n). `u` is uniform in [0, 1).
    fn sample(&self, u: f64) -> u64 {
        let uz = u * self.zetan;
        if uz < 1.0 {
            return 0;
        }
        if uz < 1.0 + 0.5f64.powf(self.theta) {
            return 1;
        }
        let ret = (self.n * (self.eta * u - self.eta + 1.0).powf(self.alpha)) as u64;
        if ret >= self.n as u64 {
            self.n as u64 - 1
        } else {
            ret
        }
    }
}

// ---------------------------------------------------------------------------
// Workload: pre-generated, replayable request stream
// ---------------------------------------------------------------------------

/// A materialized request: a set of `(obj_id, seq_num)` versioned accesses.
pub type MaterializedRequest = Vec<(u64, u64)>;

pub struct Workload {
    pub requests: Vec<MaterializedRequest>,
    pub touched_objs: Vec<u64>,
    pub dist: Dist,
    /// Length of the longest per-object dependency chain (critical path lower
    /// bound, in tasks).
    pub max_chain: u64,
}

pub struct WorkloadParams {
    pub obj_store_size: u64,
    pub request_num: usize,
    pub obj_per_req: usize,
    pub seed: u64,
}

/// Generate a replayable workload under `dist`. The same `seed` + params yield
/// the identical request stream regardless of which runtime replays it.
pub fn generate_workload(dist: Dist, p: &WorkloadParams) -> Workload {
    let mut rng = Lcg::new(p.seed);
    let zipf = match dist {
        Dist::Uniform => None,
        Dist::Zipf(theta) => Some(Zipf::new(p.obj_store_size, theta)),
    };

    let mut sample_obj = |rng: &mut Lcg| -> u64 {
        match &zipf {
            None => rng.gen_range(p.obj_store_size),
            Some(z) => z.sample(rng.next_f64()),
        }
    };

    // Per-object running version → also yields the critical-path chain length.
    let mut current_seq: std::collections::HashMap<u64, u64> = std::collections::HashMap::new();
    let mut touched = HashSet::new();
    let mut requests = Vec::with_capacity(p.request_num);
    let mut max_chain: u64 = 0;

    for _ in 0..p.request_num {
        let mut set: HashSet<u64> = HashSet::with_capacity(p.obj_per_req);
        while set.len() < p.obj_per_req {
            set.insert(sample_obj(&mut rng));
        }
        let mut request = Vec::with_capacity(p.obj_per_req);
        for obj in set {
            touched.insert(obj);
            let seq = current_seq.entry(obj).or_insert(INITIAL_VERSION);
            request.push((obj, *seq));
            let chain = *seq - INITIAL_VERSION + 1;
            if chain > max_chain {
                max_chain = chain;
            }
            *seq += 1;
        }
        requests.push(request);
    }

    let mut touched_objs: Vec<u64> = touched.into_iter().collect();
    touched_objs.sort_unstable();

    Workload {
        requests,
        touched_objs,
        dist,
        max_chain,
    }
}

// ---------------------------------------------------------------------------
// Open-loop arrival process (Poisson)
// ---------------------------------------------------------------------------

/// Generate a Poisson arrival schedule: cumulative arrival offsets (ns from
/// round start) for `n` requests at mean rate `rate_per_s`. Inter-arrival
/// times are exponentially distributed. The same seed yields the identical
/// schedule for every runtime under test, so both see the same offered load.
pub fn poisson_arrivals(rate_per_s: f64, n: usize, seed: u64) -> Vec<u64> {
    let mut rng = Lcg::new(seed ^ 0x9E37_79B9_7F4A_7C15);
    let mean_gap_ns = 1.0e9 / rate_per_s;
    let mut out = Vec::with_capacity(n);
    let mut t = 0.0f64;
    for _ in 0..n {
        // Exponential inter-arrival: -ln(1-u)/λ, with u uniform in [0,1).
        let u = rng.next_f64();
        let gap = -(1.0 - u).ln() * mean_gap_ns;
        t += gap;
        out.push(t as u64);
    }
    out
}

/// Busy-wait (spin) until `target_ns` have elapsed since `start`. This is the
/// dispatcher spin loop that paces submissions to the arrival schedule; at
/// microsecond granularity a spin is far more accurate than thread::sleep.
#[inline]
pub fn spin_until(start: Instant, target_ns: u64) {
    while (start.elapsed().as_nanos() as u64) < target_ns {
        std::hint::spin_loop();
    }
}

// ---------------------------------------------------------------------------
// Latency statistics
// ---------------------------------------------------------------------------

#[derive(Clone)]
pub struct RoundStats {
    pub throughput: f64,
    pub count: usize,
    pub mean_us: f64,
    pub p50_us: f64,
    pub p90_us: f64,
    pub p99_us: f64,
    pub p999_us: f64,
    pub max_us: f64,
}

fn percentile_us(sorted_ns: &[u64], q: f64) -> f64 {
    if sorted_ns.is_empty() {
        return 0.0;
    }
    let rank = (q * (sorted_ns.len() as f64 - 1.0)).round() as usize;
    sorted_ns[rank.min(sorted_ns.len() - 1)] as f64 / 1000.0
}

/// Summarize SAMPLED per-task latencies (nanoseconds) for percentiles, with
/// `total_count` (the true number of completed requests) driving throughput.
/// Sampling means `latencies_ns.len()` may be < `total_count`.
pub fn summarize(mut latencies_ns: Vec<u64>, total_count: usize, wall: Duration) -> RoundStats {
    let samples = latencies_ns.len();
    let throughput = if wall.as_secs_f64() > 0.0 {
        total_count as f64 / wall.as_secs_f64()
    } else {
        0.0
    };
    latencies_ns.sort_unstable();
    let mean_us = if samples > 0 {
        latencies_ns.iter().map(|&n| n as f64).sum::<f64>() / samples as f64 / 1000.0
    } else {
        0.0
    };
    RoundStats {
        throughput,
        count: total_count,
        mean_us,
        p50_us: percentile_us(&latencies_ns, 0.50),
        p90_us: percentile_us(&latencies_ns, 0.90),
        p99_us: percentile_us(&latencies_ns, 0.99),
        p999_us: percentile_us(&latencies_ns, 0.999),
        max_us: percentile_us(&latencies_ns, 1.0),
    }
}

/// Aggregate several rounds by taking the median of each metric.
pub fn median_stats(rounds: &[RoundStats]) -> RoundStats {
    fn med(mut v: Vec<f64>) -> f64 {
        v.sort_by(|a, b| a.partial_cmp(b).unwrap());
        let m = v.len() / 2;
        if v.len() % 2 == 0 {
            (v[m - 1] + v[m]) / 2.0
        } else {
            v[m]
        }
    }
    let pick = |f: fn(&RoundStats) -> f64| med(rounds.iter().map(f).collect());
    RoundStats {
        throughput: pick(|r| r.throughput),
        count: rounds.first().map(|r| r.count).unwrap_or(0),
        mean_us: pick(|r| r.mean_us),
        p50_us: pick(|r| r.p50_us),
        p90_us: pick(|r| r.p90_us),
        p99_us: pick(|r| r.p99_us),
        p999_us: pick(|r| r.p999_us),
        max_us: pick(|r| r.max_us),
    }
}
