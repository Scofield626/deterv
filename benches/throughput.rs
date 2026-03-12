//! Throughput benchmark: verified_rt (sync thread pool) vs unverified_rt (tokio).
//!
//! Run with:
//!   cargo bench --bench throughput --release
//!
//! Workload (mirrors tokio-boc):
//!   - Pre-generate REQUEST_NUM random tasks, each accessing OBJ_PER_REQ distinct
//!     objects from a pool of OBJ_STORE_SIZE objects.
//!   - Single coordinator thread submits tasks sequentially; WORKER_THREADS threads
//!     execute them concurrently.
//!   - Each task: wait on prior dependencies → spin work → signal successors.
//!   - Coordinator tracks current SeqNum per object; each submission increments it.
//!   - Throughput = tasks completed / wall-clock seconds.
//!
//! No object contention is modeled: OBJ_STORE_SIZE is chosen large enough that
//! most tasks see distinct objects (mostly initial-version, no prior waits).
//! This measures pure scheduling + registration overhead.
use deterv::unverified_rt::{spawn_task, ObjId, SeqNum, VersionedDependencyController};
use rand::Rng;
use std::collections::{HashMap, HashSet};
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::Arc;
use std::time::Instant;

// ============================================================================
// Benchmark configuration
// ============================================================================

const OBJ_STORE_SIZE: u64 = 1_000_000;
const REQUEST_NUM: usize = 100_000;
const OBJ_PER_REQ: usize = 10;
const WORKER_THREADS: usize = 8;
const BENCH_RUNS: usize = 3;

/// Spin iterations per task body.  0 = pure scheduling overhead.
/// To calibrate for ~500 µs of work, run: cargo test --bench throughput -- calibrate --nocapture
const TASK_SPIN_ITERS: u64 = 0;

const INITIAL_VERSION: u64 = 2;

// ============================================================================
// Shared workload
// ============================================================================

/// A request is a list of raw object IDs to access.
type RequestPattern = Vec<u64>;

fn generate_requests() -> Vec<RequestPattern> {
    let mut rng = rand::thread_rng();
    (0..REQUEST_NUM)
        .map(|_| {
            let mut set = HashSet::with_capacity(OBJ_PER_REQ);
            while set.len() < OBJ_PER_REQ {
                set.insert(rng.gen_range(0..OBJ_STORE_SIZE));
            }
            set.into_iter().collect()
        })
        .collect()
}

#[inline(always)]
fn task_work() {
    for _ in 0..TASK_SPIN_ITERS {
        std::hint::spin_loop();
    }
}

struct AsyncCompletionLatch {
    remaining: AtomicUsize,
    done: tokio::sync::Notify,
}

impl AsyncCompletionLatch {
    fn new(count: usize) -> Self {
        Self {
            remaining: AtomicUsize::new(count),
            done: tokio::sync::Notify::new(),
        }
    }

    fn task_done(&self) {
        if self.remaining.fetch_sub(1, Ordering::AcqRel) == 1 {
            self.done.notify_one();
        }
    }

    async fn wait_all(&self) {
        while self.remaining.load(Ordering::Acquire) != 0 {
            self.done.notified().await;
        }
    }
}

struct SyncCompletionLatch {
    remaining: AtomicUsize,
    mu: std::sync::Mutex<()>,
    cv: std::sync::Condvar,
}

impl SyncCompletionLatch {
    fn new(count: usize) -> Self {
        Self {
            remaining: AtomicUsize::new(count),
            mu: std::sync::Mutex::new(()),
            cv: std::sync::Condvar::new(),
        }
    }

    fn task_done(&self) {
        if self.remaining.fetch_sub(1, Ordering::AcqRel) == 1 {
            let _guard = self.mu.lock().unwrap();
            self.cv.notify_one();
        }
    }

    fn wait_all(&self) {
        if self.remaining.load(Ordering::Acquire) == 0 {
            return;
        }
        let mut guard = self.mu.lock().unwrap();
        while self.remaining.load(Ordering::Acquire) != 0 {
            guard = self.cv.wait(guard).unwrap();
        }
    }
}

// ============================================================================
// unverified_rt harness
// ============================================================================

fn bench_unverified(requests: &[RequestPattern]) -> f64 {
    let rt = tokio::runtime::Builder::new_multi_thread()
        .worker_threads(WORKER_THREADS)
        .build()
        .unwrap();

    rt.block_on(async {
        let controller = Arc::new(VersionedDependencyController::new());
        let mut current_seq: HashMap<u64, u64> = HashMap::new();
        let completion = Arc::new(AsyncCompletionLatch::new(REQUEST_NUM));

        let start = Instant::now();

        for obj_ids in requests {
            let obj_versions: Vec<(ObjId, SeqNum)> = obj_ids
                .iter()
                .map(|&id| {
                    let seq = current_seq.entry(id).or_insert(INITIAL_VERSION);
                    let v = (ObjId::new(id), SeqNum::new(*seq));
                    *seq += 1;
                    v
                })
                .collect();

            let task_id = controller.next_task_id();
            let completion = completion.clone();
            let _task = spawn_task(
                controller.clone(),
                obj_versions,
                task_id,
                move || async move {
                    task_work();
                    completion.task_done();
                },
            );
        }

        completion.wait_all().await;

        REQUEST_NUM as f64 / start.elapsed().as_secs_f64()
    })
}

// ============================================================================
// verified_rt mirror
//
// Cargo cannot link against the Verus-compiled verified_rt artifact directly
// (it uses vstd which is not a cargo dependency).  This mirror re-implements
// the same exec logic using the same primitives as the current verified_rt:
//   - VerifiedNotify:  Mutex<bool> + Condvar   (same as verified_rt/signal.rs)
//   - VerifiedVdc:     DashMap                 (same as verified_rt/vdc/vdc_exec.rs)
//   - VerifiedPool:    crossbeam-channel MPMC  (same as verified_rt/pool.rs)
//   - Detached submit path: no per-task result channel in the hot path
//
// The fast path (skip remove_prior when prior_handles is empty) is also mirrored.
// ============================================================================

mod verified_rt_mirror {
    use crossbeam_channel;
    use dashmap::DashMap;
    use std::sync::{Arc, Condvar, Mutex};
    use std::thread;

    pub const INITIAL_VERSION: u64 = 2;

    // -------------------------------------------------------------------------
    // VerifiedNotify — Mutex<bool> + Condvar one-shot signal
    // -------------------------------------------------------------------------

    pub struct VerifiedNotify {
        ready: Mutex<bool>,
        cvar: Condvar,
    }

    impl VerifiedNotify {
        pub fn new() -> Self {
            VerifiedNotify {
                ready: Mutex::new(false),
                cvar: Condvar::new(),
            }
        }

        pub fn notify_one(&self) {
            let mut g = self.ready.lock().unwrap();
            *g = true;
            self.cvar.notify_one();
        }

        pub fn wait(&self) {
            let mut g = self.ready.lock().unwrap();
            while !*g {
                g = self.cvar.wait(g).unwrap();
            }
        }
    }

    // -------------------------------------------------------------------------
    // VerifiedVdc — DashMap-backed versioned dependency controller
    // -------------------------------------------------------------------------

    pub struct VerifiedVdc {
        map: DashMap<(u64, u64), Arc<VerifiedNotify>>,
    }

    impl VerifiedVdc {
        pub fn new() -> Self {
            VerifiedVdc {
                map: DashMap::new(),
            }
        }

        /// Fused slot computation + handle lookup (one DashMap entry access per slot).
        pub fn register_handles(
            &self,
            obj_versions: &[(u64, u64)],
        ) -> (Vec<Arc<VerifiedNotify>>, Vec<Arc<VerifiedNotify>>) {
            let mut prior_handles = Vec::new();
            let mut next_handles = Vec::with_capacity(obj_versions.len());

            for &(obj_id, seq_num) in obj_versions {
                if seq_num > INITIAL_VERSION {
                    let h = self
                        .map
                        .entry((obj_id, seq_num))
                        .or_insert_with(|| Arc::new(VerifiedNotify::new()))
                        .clone();
                    prior_handles.push(h);
                }
                let h = self
                    .map
                    .entry((obj_id, seq_num + 1))
                    .or_insert_with(|| Arc::new(VerifiedNotify::new()))
                    .clone();
                next_handles.push(h);
            }

            (prior_handles, next_handles)
        }

        pub fn remove_prior(&self, obj_versions: &[(u64, u64)]) {
            for &(obj_id, seq_num) in obj_versions {
                self.map.remove(&(obj_id, seq_num));
            }
        }
    }

    // -------------------------------------------------------------------------
    // VerifiedPool — crossbeam-channel MPMC thread pool
    // -------------------------------------------------------------------------

    type BoxedTask = Box<dyn FnOnce() + Send + 'static>;

    pub struct VerifiedPool {
        sender: crossbeam_channel::Sender<BoxedTask>,
        workers: Vec<thread::JoinHandle<()>>,
    }

    impl VerifiedPool {
        pub fn new(n: usize) -> Self {
            let (sender, receiver) = crossbeam_channel::unbounded::<BoxedTask>();
            let mut workers = Vec::with_capacity(n);
            for _ in 0..n {
                let rx = receiver.clone();
                workers.push(thread::spawn(move || loop {
                    match rx.recv() {
                        Ok(f) => f(),
                        Err(_) => break,
                    }
                }));
            }
            VerifiedPool { sender, workers }
        }

        pub fn submit_detached<F: FnOnce() + Send + 'static>(&self, f: F) {
            let boxed: BoxedTask = Box::new(f);
            self.sender.send(boxed).expect("pool not shut down");
        }

        pub fn shutdown(self) {
            drop(self.sender);
            for w in self.workers {
                let _ = w.join();
            }
        }
    }

    // -------------------------------------------------------------------------
    // spawn_task_verified_detached mirror — register → wait → work → signal
    // -------------------------------------------------------------------------

    pub fn spawn_task_detached<F: FnOnce() + Send + 'static>(
        pool: &VerifiedPool,
        vdc: Arc<VerifiedVdc>,
        obj_versions: Vec<(u64, u64)>,
        body: F,
    ) {
        let (prior_handles, next_handles) = vdc.register_handles(&obj_versions);

        pool.submit_detached(move || {
            for h in &prior_handles {
                h.wait();
            }
            // Fast path: skip remove_prior when no prior slots were registered.
            if !prior_handles.is_empty() {
                vdc.remove_prior(&obj_versions);
            }
            body();
            for h in &next_handles {
                h.notify_one();
            }
        })
    }
}

// ============================================================================
// verified_rt harness
// ============================================================================

fn bench_verified(requests: &[RequestPattern]) -> f64 {
    use verified_rt_mirror::*;

    let pool = VerifiedPool::new(WORKER_THREADS);
    let vdc = Arc::new(VerifiedVdc::new());
    let mut current_seq: HashMap<u64, u64> = HashMap::new();
    let completion = Arc::new(SyncCompletionLatch::new(REQUEST_NUM));

    let start = Instant::now();

    for obj_ids in requests {
        let obj_versions: Vec<(u64, u64)> = obj_ids
            .iter()
            .map(|&id| {
                let seq = current_seq.entry(id).or_insert(INITIAL_VERSION);
                let v = (id, *seq);
                *seq += 1;
                v
            })
            .collect();

        let completion = completion.clone();
        spawn_task_detached(&pool, vdc.clone(), obj_versions, move || {
            task_work();
            completion.task_done();
        });
    }

    completion.wait_all();

    let elapsed = start.elapsed().as_secs_f64();
    pool.shutdown();
    REQUEST_NUM as f64 / elapsed
}

// ============================================================================
// Runner helpers
// ============================================================================

fn median(mut vals: Vec<f64>) -> f64 {
    vals.sort_by(|a, b| a.partial_cmp(b).unwrap());
    let mid = vals.len() / 2;
    if vals.len() % 2 == 0 {
        (vals[mid - 1] + vals[mid]) / 2.0
    } else {
        vals[mid]
    }
}

fn run_bench(
    label: &str,
    requests: &[RequestPattern],
    bench_fn: impl Fn(&[RequestPattern]) -> f64,
) -> f64 {
    println!("[{}]", label);
    let mut results = Vec::with_capacity(BENCH_RUNS);
    for i in 0..BENCH_RUNS {
        let tput = bench_fn(requests);
        println!("  run {}: {:>10.0} req/s", i + 1, tput);
        results.push(tput);
    }
    let m = median(results);
    println!("  median: {:>10.0} req/s", m);
    m
}

// ============================================================================
// Main
// ============================================================================

fn main() {
    println!(
        "Config: {} tasks, {} objs/req, {} obj pool, {} workers, {} spin iters",
        REQUEST_NUM, OBJ_PER_REQ, OBJ_STORE_SIZE, WORKER_THREADS, TASK_SPIN_ITERS
    );
    println!("Generating requests...");
    let requests = generate_requests();

    println!();
    let v = run_bench("verified_rt  ", &requests, bench_verified);

    println!();
    let u = run_bench("unverified_rt", &requests, bench_unverified);

    println!();
    println!("ratio (unverified / verified): {:.2}x", u / v);
}
