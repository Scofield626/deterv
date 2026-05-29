//! Throughput benchmark variants for runtime fairness review.
//!
//! Run with:
//!   cargo bench --bench throughput --release
//!
//! Variants:
//!   - `tokio_unverified_api`: current public `unverified_rt::spawn_task` path
//!   - `sync_verified_lifecycle_mirror`: joinable sync mirror of the current
//!     verified runtime lifecycle
//!   - `sync_detached_control`: detached sync control kept to isolate handle
//!     creation and executor-overhead effects
//!
//! Workload:
//!   - Pre-generate REQUEST_NUM random tasks, each accessing OBJ_PER_REQ
//!     distinct objects from a pool of OBJ_STORE_SIZE objects.
//!   - Single coordinator thread submits tasks sequentially; WORKER_THREADS
//!     workers execute them concurrently.
//!   - Each task: wait on prior dependencies -> spin work -> signal successors.
//!   - Coordinator tracks current SeqNum per object; each submission increments
//!     it.
//!   - Throughput = tasks completed / wall-clock seconds.
//!
//! The current constants intentionally emphasize scheduling and registration
//! cost. Variant order is randomized per round to reduce order bias.
use deterv::unverified_rt::{spawn_task, ObjId, SeqNum, VersionedDependencyController};
use rand::seq::SliceRandom;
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
const WARMUP_RUNS: usize = 1;
const BENCH_RUNS: usize = 3;

/// Spin iterations per task body. 0 = pure scheduling overhead.
const TASK_SPIN_ITERS: u64 = 0;

const INITIAL_VERSION: u64 = 2;

// ============================================================================
// Shared workload
// ============================================================================

/// A request is a list of raw object IDs to access.
type RequestPattern = Vec<u64>;

struct Workload {
    requests: Vec<RequestPattern>,
    touched_objs: Vec<u64>,
}

fn generate_workload() -> Workload {
    let mut rng = rand::thread_rng();
    let mut touched_objs = HashSet::new();
    let requests = (0..REQUEST_NUM)
        .map(|_| {
            let mut set = HashSet::with_capacity(OBJ_PER_REQ);
            while set.len() < OBJ_PER_REQ {
                let obj_id = rng.gen_range(0..OBJ_STORE_SIZE);
                set.insert(obj_id);
                touched_objs.insert(obj_id);
            }
            set.into_iter().collect()
        })
        .collect();

    let mut touched_objs: Vec<u64> = touched_objs.into_iter().collect();
    touched_objs.sort_unstable();

    Workload {
        requests,
        touched_objs,
    }
}

#[inline(always)]
fn task_work() {
    for _ in std::iter::repeat_n((), TASK_SPIN_ITERS as usize) {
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

fn bench_tokio_unverified_api(workload: &Workload) -> f64 {
    let rt = tokio::runtime::Builder::new_multi_thread()
        .worker_threads(WORKER_THREADS)
        .build()
        .unwrap();

    rt.block_on(async {
        let controller = Arc::new(VersionedDependencyController::new());
        let mut current_seq: HashMap<u64, u64> = HashMap::new();
        let completion = Arc::new(AsyncCompletionLatch::new(workload.requests.len()));

        let start = Instant::now();

        for obj_ids in &workload.requests {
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
            let _handle = spawn_task(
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

        workload.requests.len() as f64 / start.elapsed().as_secs_f64()
    })
}

// ============================================================================
// verified_rt mirrors
//
// Cargo cannot link against the Verus-compiled verified_rt artifact directly
// because it depends on `vstd`, so the benchmark mirrors the current exec
// choices using ordinary Rust.
// ============================================================================

mod verified_rt_mirror {
    use dashmap::DashMap;
    use std::panic::{self, AssertUnwindSafe};
    use std::sync::atomic::{AtomicU64, Ordering};
    use std::sync::{Arc, Condvar, Mutex};
    use std::thread;

    pub const INITIAL_VERSION: u64 = 2;

    // -------------------------------------------------------------------------
    // TrustedNotify — Mutex<bool> + Condvar one-shot signal
    // -------------------------------------------------------------------------

    pub struct TrustedNotify {
        ready: Mutex<bool>,
        cvar: Condvar,
    }

    impl TrustedNotify {
        pub fn new() -> Self {
            TrustedNotify {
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
    // TrustedVdc — DashMap-backed versioned dependency controller
    // -------------------------------------------------------------------------

    pub struct TrustedVdc {
        map: DashMap<(u64, u64), Arc<TrustedNotify>>,
        next_id: AtomicU64,
    }

    impl TrustedVdc {
        pub fn new() -> Self {
            TrustedVdc {
                map: DashMap::new(),
                next_id: AtomicU64::new(0),
            }
        }

        pub fn next_task_id(&self) -> u64 {
            self.next_id.fetch_add(1, Ordering::Relaxed)
        }

        pub fn pre_publish_initial_slots(&self, obj_ids: &[u64]) {
            for &obj_id in obj_ids {
                let signal = Arc::new(TrustedNotify::new());
                signal.notify_one();
                self.map.insert((obj_id, INITIAL_VERSION), signal);
            }
        }

        pub fn register_handles_lifecycle(
            &self,
            obj_versions: &[(u64, u64)],
        ) -> (Vec<Arc<TrustedNotify>>, Vec<Arc<TrustedNotify>>) {
            let mut prior_handles = Vec::with_capacity(obj_versions.len());
            let mut next_handles = Vec::with_capacity(obj_versions.len());

            for &(obj_id, seq_num) in obj_versions {
                let prior_handle = self
                    .map
                    .entry((obj_id, seq_num))
                    .or_insert_with(|| Arc::new(TrustedNotify::new()))
                    .clone();
                prior_handles.push(prior_handle);

                let next_handle = self
                    .map
                    .entry((obj_id, seq_num + 1))
                    .or_insert_with(|| Arc::new(TrustedNotify::new()))
                    .clone();
                next_handles.push(next_handle);
            }

            (prior_handles, next_handles)
        }

        pub fn register_handles_detached_control(
            &self,
            obj_versions: &[(u64, u64)],
        ) -> (Vec<Arc<TrustedNotify>>, Vec<Arc<TrustedNotify>>) {
            let mut prior_handles = Vec::new();
            let mut next_handles = Vec::with_capacity(obj_versions.len());

            for &(obj_id, seq_num) in obj_versions {
                if seq_num > INITIAL_VERSION {
                    let handle = self
                        .map
                        .entry((obj_id, seq_num))
                        .or_insert_with(|| Arc::new(TrustedNotify::new()))
                        .clone();
                    prior_handles.push(handle);
                }

                let handle = self
                    .map
                    .entry((obj_id, seq_num + 1))
                    .or_insert_with(|| Arc::new(TrustedNotify::new()))
                    .clone();
                next_handles.push(handle);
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
    // TrustedPool — crossbeam-channel MPMC thread pool
    // -------------------------------------------------------------------------

    type BoxedTask = Box<dyn FnOnce() + Send + 'static>;

    pub struct TrustedPool {
        sender: crossbeam_channel::Sender<BoxedTask>,
        workers: Vec<thread::JoinHandle<()>>,
    }

    pub struct PoolHandle<T> {
        rx: crossbeam_channel::Receiver<Result<T, String>>,
    }

    impl TrustedPool {
        pub fn new(n: usize) -> Self {
            let (sender, receiver) = crossbeam_channel::unbounded::<BoxedTask>();
            let mut workers = Vec::with_capacity(n);
            for _ in 0..n {
                let rx = receiver.clone();
                workers.push(thread::spawn(move || {
                    while let Ok(f) = rx.recv() {
                        f()
                    }
                }));
            }
            TrustedPool { sender, workers }
        }

        pub fn submit<F, T>(&self, f: F) -> PoolHandle<T>
        where
            F: FnOnce() -> T + Send + 'static,
            T: Send + 'static,
        {
            let (tx, rx) = crossbeam_channel::bounded(1);

            let boxed: BoxedTask = Box::new(move || {
                let result = panic::catch_unwind(AssertUnwindSafe(f));
                let _ = tx.send(result.map_err(|e| {
                    if let Some(s) = e.downcast_ref::<&str>() {
                        s.to_string()
                    } else if let Some(s) = e.downcast_ref::<String>() {
                        s.clone()
                    } else {
                        "unknown panic".to_string()
                    }
                }));
            });

            self.sender.send(boxed).expect("pool not shut down");
            PoolHandle { rx }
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

    impl<T> PoolHandle<T> {
        #[allow(dead_code)]
        pub fn join(self) -> Result<T, String> {
            self.rx
                .recv()
                .expect("worker dropped sender without sending result")
        }
    }

    // -------------------------------------------------------------------------
    // Task mirrors
    // -------------------------------------------------------------------------

    pub fn spawn_task_lifecycle<F, T>(
        pool: &TrustedPool,
        vdc: Arc<TrustedVdc>,
        obj_versions: Vec<(u64, u64)>,
        task_id: u64,
        body: F,
    ) -> PoolHandle<T>
    where
        F: FnOnce() -> T + Send + 'static,
        T: Send + 'static,
    {
        let _ = task_id;
        let (prior_handles, next_handles) = vdc.register_handles_lifecycle(&obj_versions);

        pool.submit(move || {
            for handle in &prior_handles {
                handle.wait();
            }
            if !obj_versions.is_empty() {
                vdc.remove_prior(&obj_versions);
            }
            let value = body();
            for handle in &next_handles {
                handle.notify_one();
            }
            value
        })
    }

    pub fn spawn_task_detached_control<F: FnOnce() + Send + 'static>(
        pool: &TrustedPool,
        vdc: Arc<TrustedVdc>,
        obj_versions: Vec<(u64, u64)>,
        body: F,
    ) {
        let (prior_handles, next_handles) = vdc.register_handles_detached_control(&obj_versions);

        pool.submit_detached(move || {
            for handle in &prior_handles {
                handle.wait();
            }
            if !prior_handles.is_empty() {
                vdc.remove_prior(&obj_versions);
            }
            body();
            for handle in &next_handles {
                handle.notify_one();
            }
        })
    }
}

fn bench_sync_verified_lifecycle_mirror(workload: &Workload) -> f64 {
    use verified_rt_mirror::*;

    let pool = TrustedPool::new(WORKER_THREADS);
    let vdc = Arc::new(TrustedVdc::new());
    vdc.pre_publish_initial_slots(&workload.touched_objs);

    let mut current_seq: HashMap<u64, u64> = HashMap::new();
    let completion = Arc::new(SyncCompletionLatch::new(workload.requests.len()));

    let start = Instant::now();

    for obj_ids in &workload.requests {
        let obj_versions: Vec<(u64, u64)> = obj_ids
            .iter()
            .map(|&id| {
                let seq = current_seq.entry(id).or_insert(INITIAL_VERSION);
                let v = (id, *seq);
                *seq += 1;
                v
            })
            .collect();

        let task_id = vdc.next_task_id();
        let completion = completion.clone();
        let _handle = spawn_task_lifecycle(&pool, vdc.clone(), obj_versions, task_id, move || {
            task_work();
            completion.task_done();
        });
    }

    completion.wait_all();

    let elapsed = start.elapsed().as_secs_f64();
    pool.shutdown();
    workload.requests.len() as f64 / elapsed
}

fn bench_sync_detached_control(workload: &Workload) -> f64 {
    use verified_rt_mirror::*;

    let pool = TrustedPool::new(WORKER_THREADS);
    let vdc = Arc::new(TrustedVdc::new());
    let mut current_seq: HashMap<u64, u64> = HashMap::new();
    let completion = Arc::new(SyncCompletionLatch::new(workload.requests.len()));

    let start = Instant::now();

    for obj_ids in &workload.requests {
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
        spawn_task_detached_control(&pool, vdc.clone(), obj_versions, move || {
            task_work();
            completion.task_done();
        });
    }

    completion.wait_all();

    let elapsed = start.elapsed().as_secs_f64();
    pool.shutdown();
    workload.requests.len() as f64 / elapsed
}

// ============================================================================
// Runner helpers
// ============================================================================

type BenchFn = fn(&Workload) -> f64;

struct BenchVariant {
    label: &'static str,
    bench: BenchFn,
}

fn median(mut vals: Vec<f64>) -> f64 {
    vals.sort_by(|a, b| a.partial_cmp(b).unwrap());
    let mid = vals.len() / 2;
    if vals.len().is_multiple_of(2) {
        (vals[mid - 1] + vals[mid]) / 2.0
    } else {
        vals[mid]
    }
}

fn median_for(results: &[(&'static str, f64)], label: &str) -> f64 {
    results
        .iter()
        .find_map(|(name, throughput)| (*name == label).then_some(*throughput))
        .unwrap()
}

fn run_suite(workload: &Workload, variants: &[BenchVariant]) -> Vec<(&'static str, f64)> {
    let mut rng = rand::thread_rng();
    let mut results: HashMap<&'static str, Vec<f64>> = variants
        .iter()
        .map(|variant| (variant.label, Vec::with_capacity(BENCH_RUNS)))
        .collect();

    for warmup in 0..WARMUP_RUNS {
        let mut order: Vec<usize> = (0..variants.len()).collect();
        order.shuffle(&mut rng);
        println!("[warmup round {}]", warmup + 1);
        for idx in order {
            let variant = &variants[idx];
            let throughput = (variant.bench)(workload);
            println!("  {:<32} {:>10.0} req/s", variant.label, throughput);
        }
        println!();
    }

    for round in 0..BENCH_RUNS {
        let mut order: Vec<usize> = (0..variants.len()).collect();
        order.shuffle(&mut rng);
        println!("[measurement round {}]", round + 1);
        for idx in order {
            let variant = &variants[idx];
            let throughput = (variant.bench)(workload);
            println!("  {:<32} {:>10.0} req/s", variant.label, throughput);
            results.get_mut(variant.label).unwrap().push(throughput);
        }
        println!();
    }

    println!("[median]");
    variants
        .iter()
        .map(|variant| {
            let throughput = median(results.remove(variant.label).unwrap());
            println!("  {:<32} {:>10.0} req/s", variant.label, throughput);
            (variant.label, throughput)
        })
        .collect()
}

// ============================================================================
// Main
// ============================================================================

fn main() {
    println!(
        "Config: {} tasks, {} objs/req, {} obj pool, {} workers, {} spin iters",
        REQUEST_NUM, OBJ_PER_REQ, OBJ_STORE_SIZE, WORKER_THREADS, TASK_SPIN_ITERS
    );
    println!(
        "Warmup: {} round(s); measurement: {} round(s)",
        WARMUP_RUNS, BENCH_RUNS
    );
    println!("Generating workload...");
    let workload = generate_workload();
    println!("Touched objects: {}", workload.touched_objs.len());
    println!();

    let variants = [
        BenchVariant {
            label: "tokio_unverified_api",
            bench: bench_tokio_unverified_api,
        },
        BenchVariant {
            label: "sync_verified_lifecycle_mirror",
            bench: bench_sync_verified_lifecycle_mirror,
        },
        BenchVariant {
            label: "sync_detached_control",
            bench: bench_sync_detached_control,
        },
    ];

    let results = run_suite(&workload, &variants);
    let tokio = median_for(&results, "tokio_unverified_api");
    let verified_lifecycle = median_for(&results, "sync_verified_lifecycle_mirror");
    let detached = median_for(&results, "sync_detached_control");

    println!();
    println!(
        "ratio (tokio_unverified_api / sync_verified_lifecycle_mirror): {:.2}x",
        tokio / verified_lifecycle
    );
    println!(
        "ratio (tokio_unverified_api / sync_detached_control): {:.2}x",
        tokio / detached
    );
}
