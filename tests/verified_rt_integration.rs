/// Integration tests for the synchronous runtime pattern (`verified_rt`).
///
/// The `verified_rt` module is verified by the Verus CLI and compiled into
/// a separate artifact; Cargo tests cannot directly link against it.
/// These tests are runtime smoke tests only. They validate the same
/// synchronization pattern using the same underlying primitives
/// (`Mutex<bool>` + `Condvar` blocking signal, `RwLock<HashMap>`, thread pool
/// + `mpsc`) to confirm the exec logic is correct.
///
/// They do not exercise the tracked `TakeCap` / `PublishCap` API directly,
/// because Cargo tests cannot call into the separate Verus artifact or
/// construct tracked proof values. The cap-consuming path is covered by
/// `./scripts/verus-check.sh` over:
///   - `verified_rt/vdc/vdc_exec.rs`: pending-cap registration and threading
///   - `verified_rt/task.rs`: waited-permit materialization and successor publication
///   - `verified_rt/authority_cell.rs`: slot/auth binding on cap consumption
///
/// Test coverage:
///   - `AuthorityCell` semantics: slot-local publish/wait behavior over the
///     one-shot blocking substrate
///   - `TrustedVdc` semantics: prior/next cell creation matching the async VDC
///   - `TrustedPool` semantics: fixed-size thread pool with MPSC work queue
///   - Ordering guarantees: linear chain, diamond DAG, independent tasks
use std::collections::HashMap;
use std::sync::atomic::{AtomicU64, Ordering};
use std::sync::{Arc, Condvar, Mutex, RwLock};

// ============================================================================
// Mirrors of verified_rt exec types for Cargo-test use
// ============================================================================

/// Mirror of the `verified_rt::signal` blocking substrate
/// (`TrustedNotify` / `GhostOneShot<phase>`).
/// One-shot blocking signal backed by `Mutex<bool>` + `Condvar`.  In the Verus
/// artifact `GhostOneShot` additionally relays a tracked `phase` token under a
/// fixed predicate; that payload is ghost-only and has no exec representation,
/// so this mirror — which exercises only the wakeup substrate — is unchanged.
struct TrustedNotify {
    ready: Mutex<bool>,
    cvar: Condvar,
}

impl TrustedNotify {
    fn new() -> Self {
        TrustedNotify {
            ready: Mutex::new(false),
            cvar: Condvar::new(),
        }
    }

    fn notify_one(&self) {
        let mut guard = self.ready.lock().unwrap();
        *guard = true;
        self.cvar.notify_one();
    }

    fn wait(&self) {
        let mut guard = self.ready.lock().unwrap();
        while !*guard {
            guard = self.cvar.wait(guard).unwrap();
        }
    }
}

/// Mirror of `verified_rt::authority_cell::AuthorityCell`.
/// This smoke-test mirror models only the blocking wakeup substrate.
///
/// In the Verus artifact the cell now drives the **real** `AuthorityProtocol`
/// SM: `publish_permit` runs the verified `do_publish` (deposit) and relays the
/// `Ready` phase token through `GhostOneShot::send`; `wait_and_take` runs
/// `GhostOneShot::wait` + the verified `do_take` (withdraw) — no `assume_new`.
/// Those tracked transitions are ghost-only at runtime, so this exec mirror
/// (which only needs the notify/wait happens-before) is unchanged.
struct AuthorityCell {
    signal: TrustedNotify,
}

impl AuthorityCell {
    fn new() -> Self {
        AuthorityCell {
            signal: TrustedNotify::new(),
        }
    }

    fn wait(&self) {
        self.signal.wait();
    }

    /// Mirrors `publish_permit(publish_cap, phase, permit)`; the three tracked
    /// arguments are ghost-only, so the exec substrate is just the notify.
    fn publish_permit(&self) {
        self.signal.notify_one();
    }
}

/// Mirror of `verified_rt::vdc::TrustedVdc`.
/// Versioned dependency controller using `RwLock<HashMap>`.
struct TrustedVdc {
    map: RwLock<HashMap<(u64, u64), Arc<AuthorityCell>>>,
    initial_version: u64,
}

const INITIAL_VERSION: u64 = 2;

impl TrustedVdc {
    fn new() -> Self {
        TrustedVdc {
            map: RwLock::new(HashMap::new()),
            initial_version: INITIAL_VERSION,
        }
    }

    #[allow(dead_code)]
    fn get_or_create(&self, obj_id: u64, seq_num: u64) -> Arc<AuthorityCell> {
        let mut guard = self.map.write().unwrap();
        guard
            .entry((obj_id, seq_num))
            .or_insert_with(|| Arc::new(AuthorityCell::new()))
            .clone()
    }

    /// Pre-publish the initial-version cell for each object in `objs`.
    ///
    /// Mirrors `TrustedVdc::pre_publish_initial_cells`: inserts an already-notified
    /// `AuthorityCell` for `(obj, INITIAL_VERSION)` so that tasks whose prior slot
    /// is the initial version acquire it through `wait_and_take` like any other slot
    /// (the wait returns immediately because the signal is already set).
    fn pre_publish_initial(&self, objs: &[u64]) {
        let mut guard = self.map.write().unwrap();
        for obj_id in objs {
            let cell = Arc::new(AuthorityCell::new());
            cell.publish_permit(); // pre-notified — wait returns immediately
            guard.insert((*obj_id, self.initial_version), cell);
        }
    }

    fn get_prior_and_update(
        &self,
        obj_versions: &[(u64, u64)],
    ) -> (Vec<Arc<AuthorityCell>>, Vec<Arc<AuthorityCell>>) {
        let mut prior_cells = Vec::new();
        let mut next_cells = Vec::with_capacity(obj_versions.len());

        // Single lock acquisition for all slot lookups/insertions,
        // mirroring the fused register_handles_primitive.
        // All prior slots are included (initial-version cells are pre-published
        // via pre_publish_initial, so wait_and_take returns immediately for them).
        let mut guard = self.map.write().unwrap();
        for (obj_id, seq_num) in obj_versions {
            let handle = guard
                .entry((*obj_id, *seq_num))
                .or_insert_with(|| Arc::new(AuthorityCell::new()))
                .clone();
            prior_cells.push(handle);
            let handle = guard
                .entry((*obj_id, *seq_num + 1))
                .or_insert_with(|| Arc::new(AuthorityCell::new()))
                .clone();
            next_cells.push(handle);
        }

        (prior_cells, next_cells)
    }

    fn remove_prior(&self, obj_versions: &[(u64, u64)]) {
        let mut guard = self.map.write().unwrap();
        for (obj_id, seq_num) in obj_versions {
            guard.remove(&(*obj_id, *seq_num));
        }
    }
}

fn publish_successors(cells: &[Arc<AuthorityCell>]) {
    for cell in cells {
        cell.publish_permit();
    }
}

// ============================================================================
// Mirror of verified_rt::pool — thread pool with MPSC work queue
// ============================================================================

type BoxedTask = Box<dyn FnOnce() + Send + 'static>;

/// Mirror of `verified_rt::pool::TrustedPool`.
struct TrustedPool {
    sender: std::sync::mpsc::Sender<BoxedTask>,
    workers: Vec<std::thread::JoinHandle<()>>,
}

/// Mirror of `verified_rt::pool::PoolHandle`.
struct PoolHandle<T> {
    rx: std::sync::mpsc::Receiver<Result<T, String>>,
}

impl TrustedPool {
    fn new(num_threads: usize) -> Self {
        assert!(
            num_threads > 0,
            "TrustedPool requires at least one worker thread"
        );
        let (sender, receiver) = std::sync::mpsc::channel::<BoxedTask>();
        let receiver = Arc::new(Mutex::new(receiver));

        let mut workers = Vec::with_capacity(num_threads);
        for _ in 0..num_threads {
            let rx = receiver.clone();
            workers.push(std::thread::spawn(move || loop {
                let task = {
                    let guard = rx.lock().unwrap();
                    guard.recv()
                };
                match task {
                    Ok(f) => f(),
                    Err(_) => break,
                }
            }));
        }

        TrustedPool { sender, workers }
    }

    fn submit<F, T>(&self, f: F) -> PoolHandle<T>
    where
        F: FnOnce() -> T + Send + 'static,
        T: Send + 'static,
    {
        let (tx, rx) = std::sync::mpsc::channel();

        let boxed: BoxedTask = Box::new(move || {
            let result = std::panic::catch_unwind(std::panic::AssertUnwindSafe(f));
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

    fn shutdown(self) {
        drop(self.sender);
        for w in self.workers {
            let _ = w.join();
        }
    }
}

impl<T> PoolHandle<T> {
    fn join(self) -> Result<T, String> {
        self.rx
            .recv()
            .expect("worker dropped sender without sending result")
    }
}

/// Mirror of `verified_rt::task::spawn_task_verified_concurrent`.
///
/// The concurrent path differs from the sequential path: the worker itself
/// performs the commit (here a no-op since ghost code is erased) between body
/// execution and signaling successors.  This validates the same ordering
/// guarantees hold when commit happens on the worker side.
fn spawn_task_verified_concurrent<F: FnOnce() -> T + Send + 'static, T: Send + 'static>(
    pool: &TrustedPool,
    vdc: Arc<TrustedVdc>,
    obj_versions: Vec<(u64, u64)>,
    body: F,
) -> PoolHandle<T> {
    let (prior_cells, next_cells) = vdc.get_prior_and_update(&obj_versions);

    pool.submit(move || {
        // Phase 1: wait on predecessors
        for cell in prior_cells.iter() {
            cell.wait();
        }
        vdc.remove_prior(&obj_versions);

        // Phase 2: execute body
        let value = body();

        // Phase 3: commit (ghost in verified code — no-op here)

        // Phase 4: signal successors
        publish_successors(&next_cells);
        value
    })
}

// ============================================================================
// AuthorityCell / TrustedNotify unit tests
// ============================================================================

#[test]
fn authority_cell_wait_single_thread() {
    let cell = AuthorityCell::new();
    cell.publish_permit();
    cell.wait(); // should return immediately
}

#[test]
fn authority_cell_wait_across_threads() {
    let cell = Arc::new(AuthorityCell::new());
    let c = cell.clone();
    let t = std::thread::spawn(move || {
        std::thread::sleep(std::time::Duration::from_millis(10));
        c.publish_permit();
    });
    cell.wait();
    t.join().unwrap();
}

#[test]
fn notify_wait_single_thread() {
    let signal = TrustedNotify::new();
    signal.notify_one();
    signal.wait(); // should return immediately
}

#[test]
fn notify_wait_across_threads() {
    let signal = Arc::new(TrustedNotify::new());
    let s = signal.clone();
    let t = std::thread::spawn(move || {
        std::thread::sleep(std::time::Duration::from_millis(10));
        s.notify_one();
    });
    signal.wait();
    t.join().unwrap();
}

// ============================================================================
// TrustedPool unit tests
// ============================================================================

#[test]
fn pool_basic_submit_and_join() {
    let pool = TrustedPool::new(2);
    let h = pool.submit(|| 42);
    assert_eq!(h.join().unwrap(), 42);
    pool.shutdown();
}

#[test]
fn pool_multiple_tasks() {
    let pool = TrustedPool::new(4);
    let counter = Arc::new(AtomicU64::new(0));
    let mut handles = Vec::new();
    for _ in 0..20 {
        let c = counter.clone();
        handles.push(pool.submit(move || {
            c.fetch_add(1, Ordering::SeqCst);
        }));
    }
    for h in handles {
        h.join().unwrap();
    }
    assert_eq!(counter.load(Ordering::SeqCst), 20);
    pool.shutdown();
}

#[test]
#[should_panic(expected = "TrustedPool requires at least one worker thread")]
fn pool_zero_threads_panics() {
    let _pool = TrustedPool::new(0);
}

#[test]
fn pool_panic_captured() {
    let pool = TrustedPool::new(2);
    let h = pool.submit(|| -> () {
        panic!("test panic");
    });
    let result = h.join();
    assert!(result.is_err());
    assert!(result.unwrap_err().contains("test panic"));
    // Pool should still be usable after a task panics
    let h2 = pool.submit(|| 99);
    assert_eq!(h2.join().unwrap(), 99);
    pool.shutdown();
}

// ============================================================================
// VDC + spawn_task_verified integration tests
// ============================================================================

/// Linear chain: T1 → T2 → T3 on a single object.
/// Validates that prior dependencies enforce sequential ordering.
#[test]
fn sync_vdc_linear_chain() {
    let pool = TrustedPool::new(4);
    let vdc = Arc::new(TrustedVdc::new());
    let obj = 42u64;
    // Pre-publish the initial-version cell so that T1's prior slot is already
    // notified when it calls wait_and_take.
    vdc.pre_publish_initial(&[obj]);
    let counter = Arc::new(AtomicU64::new(0));
    let order = Arc::new([const { AtomicU64::new(0) }; 3]);

    let c = counter.clone();
    let o = order.clone();
    let t1 = spawn_task_verified_concurrent(&pool, vdc.clone(), vec![(obj, 2)], move || {
        o[0].store(c.fetch_add(1, Ordering::SeqCst), Ordering::SeqCst);
    });

    let c = counter.clone();
    let o = order.clone();
    let t2 = spawn_task_verified_concurrent(&pool, vdc.clone(), vec![(obj, 3)], move || {
        o[1].store(c.fetch_add(1, Ordering::SeqCst), Ordering::SeqCst);
    });

    let c = counter.clone();
    let o = order.clone();
    let t3 = spawn_task_verified_concurrent(&pool, vdc.clone(), vec![(obj, 4)], move || {
        o[2].store(c.fetch_add(1, Ordering::SeqCst), Ordering::SeqCst);
    });

    t1.join().unwrap();
    t2.join().unwrap();
    t3.join().unwrap();

    let p0 = order[0].load(Ordering::SeqCst);
    let p1 = order[1].load(Ordering::SeqCst);
    let p2 = order[2].load(Ordering::SeqCst);
    assert!(p0 < p1, "T1 ({p0}) must run before T2 ({p1})");
    assert!(p1 < p2, "T2 ({p1}) must run before T3 ({p2})");
    pool.shutdown();
}

/// Diamond DAG: T1 → {T2, T3} → T4.
/// T1 writes objects A and B at version 2.
/// T2 writes A at version 3, T3 writes B at version 3.
/// T4 writes both at version 4 — must wait for T2 and T3.
#[test]
fn sync_vdc_diamond_dag() {
    let pool = TrustedPool::new(4);
    let vdc = Arc::new(TrustedVdc::new());
    let obj_a = 1u64;
    let obj_b = 2u64;
    // Pre-publish initial-version cells for both objects touched by T1.
    vdc.pre_publish_initial(&[obj_a, obj_b]);

    let counter = Arc::new(AtomicU64::new(0));
    let order = Arc::new([const { AtomicU64::new(0) }; 4]);

    let c = counter.clone();
    let o = order.clone();
    let t1 = spawn_task_verified_concurrent(
        &pool,
        vdc.clone(),
        vec![(obj_a, 2), (obj_b, 2)],
        move || {
            o[0].store(c.fetch_add(1, Ordering::SeqCst), Ordering::SeqCst);
        },
    );

    let c = counter.clone();
    let o = order.clone();
    let t2 = spawn_task_verified_concurrent(&pool, vdc.clone(), vec![(obj_a, 3)], move || {
        o[1].store(c.fetch_add(1, Ordering::SeqCst), Ordering::SeqCst);
    });

    let c = counter.clone();
    let o = order.clone();
    let t3 = spawn_task_verified_concurrent(&pool, vdc.clone(), vec![(obj_b, 3)], move || {
        o[2].store(c.fetch_add(1, Ordering::SeqCst), Ordering::SeqCst);
    });

    let c = counter.clone();
    let o = order.clone();
    let t4 = spawn_task_verified_concurrent(
        &pool,
        vdc.clone(),
        vec![(obj_a, 4), (obj_b, 4)],
        move || {
            o[3].store(c.fetch_add(1, Ordering::SeqCst), Ordering::SeqCst);
        },
    );

    t1.join().unwrap();
    t2.join().unwrap();
    t3.join().unwrap();
    t4.join().unwrap();

    let p = |i: usize| order[i].load(Ordering::SeqCst);
    assert!(p(0) < p(1), "T1 ({}) must run before T2 ({})", p(0), p(1));
    assert!(p(0) < p(2), "T1 ({}) must run before T3 ({})", p(0), p(2));
    assert!(p(1) < p(3), "T2 ({}) must run before T4 ({})", p(1), p(3));
    assert!(p(2) < p(3), "T3 ({}) must run before T4 ({})", p(2), p(3));
    pool.shutdown();
}

/// Independent tasks with disjoint objects should all complete without
/// being blocked by each other.
#[test]
fn sync_vdc_independent_tasks() {
    let pool = TrustedPool::new(4);
    let vdc = Arc::new(TrustedVdc::new());
    // Pre-publish initial-version cells for all 10 unique objects.
    let init_objs: Vec<u64> = (0u64..10).map(|i| 100 + i).collect();
    vdc.pre_publish_initial(&init_objs);
    let completed = Arc::new(AtomicU64::new(0));
    let mut handles = Vec::new();

    for i in 0u64..10 {
        let c = completed.clone();
        // Each task writes a unique object at version 2 (initial).
        let h = spawn_task_verified_concurrent(&pool, vdc.clone(), vec![(100 + i, 2)], move || {
            c.fetch_add(1, Ordering::SeqCst);
        });
        handles.push(h);
    }

    for h in handles {
        h.join().unwrap();
    }

    assert_eq!(completed.load(Ordering::SeqCst), 10);
    pool.shutdown();
}

// ============================================================================
// Concurrent commit path tests
// ============================================================================

/// Concurrent path: linear chain T1 → T2 → T3.
/// Validates that the worker-side commit path preserves ordering.
#[test]
fn sync_vdc_concurrent_linear_chain() {
    let pool = TrustedPool::new(4);
    let vdc = Arc::new(TrustedVdc::new());
    let obj = 42u64;
    // Pre-publish the initial-version cell so T1's prior slot is already notified.
    vdc.pre_publish_initial(&[obj]);
    let counter = Arc::new(AtomicU64::new(0));
    let order = Arc::new([const { AtomicU64::new(0) }; 3]);

    let c = counter.clone();
    let o = order.clone();
    let t1 = spawn_task_verified_concurrent(&pool, vdc.clone(), vec![(obj, 2)], move || {
        o[0].store(c.fetch_add(1, Ordering::SeqCst), Ordering::SeqCst);
    });

    let c = counter.clone();
    let o = order.clone();
    let t2 = spawn_task_verified_concurrent(&pool, vdc.clone(), vec![(obj, 3)], move || {
        o[1].store(c.fetch_add(1, Ordering::SeqCst), Ordering::SeqCst);
    });

    let c = counter.clone();
    let o = order.clone();
    let t3 = spawn_task_verified_concurrent(&pool, vdc.clone(), vec![(obj, 4)], move || {
        o[2].store(c.fetch_add(1, Ordering::SeqCst), Ordering::SeqCst);
    });

    t1.join().unwrap();
    t2.join().unwrap();
    t3.join().unwrap();

    let p0 = order[0].load(Ordering::SeqCst);
    let p1 = order[1].load(Ordering::SeqCst);
    let p2 = order[2].load(Ordering::SeqCst);
    assert!(p0 < p1, "T1 ({p0}) must run before T2 ({p1})");
    assert!(p1 < p2, "T2 ({p1}) must run before T3 ({p2})");
    pool.shutdown();
}
