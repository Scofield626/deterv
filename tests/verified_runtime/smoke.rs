use std::process;

use super::runtime::{init_runtime, obj_id, seq_num, spawn_task, DirectRuntime, Reader};
use crate::framework::spec::runtime::DeterministicRuntime;
use crate::framework::types::{ObjId, SeqNum};
use vstd::prelude::*;

/// A boxed closure, so one run can spawn different closures.
type Boxed<R> = Box<dyn Fn(&mut Reader<u64>) -> (R, Vec<(ObjId, u64)>) + Send>;

/// Spawn `body` into a run of boxed closures.
#[verifier::external]
fn spawn<R: Send + 'static>(
    rt: &mut DirectRuntime<Boxed<R>>,
    obj_versions: Vec<(ObjId, SeqNum)>,
    body: impl Fn(&mut Reader<u64>) -> (R, Vec<(ObjId, u64)>) + Send + 'static,
) {
    spawn_task(rt, obj_versions, Box::new(body) as Boxed<R>)
}

pub struct SmokeCaseResult {
    pub name: &'static str,
    pub passed: bool,
}

pub fn run_smoke_cli() {
    let cases = [
        SmokeCaseResult {
            name: "mixed_initial_dependencies",
            passed: smoke_mixed_initial_dependencies(),
        },
        SmokeCaseResult {
            name: "pool_queue_wakeup",
            passed: smoke_pool_queue_wakeup(),
        },
        SmokeCaseResult {
            name: "async_handoff",
            passed: smoke_async_handoff(),
        },
        SmokeCaseResult {
            name: "async_pending_wait",
            passed: smoke_async_pending_wait(),
        },
        SmokeCaseResult {
            name: "unpublished_take_panics",
            passed: smoke_unpublished_take_panics(),
        },
        SmokeCaseResult {
            name: "async_shutdown",
            passed: smoke_async_shutdown(),
        },
        SmokeCaseResult {
            name: "cross_worker_wakes",
            passed: smoke_cross_worker_wakes(),
        },
        SmokeCaseResult {
            name: "pool_contract",
            passed: smoke_pool_contract(),
        },
        SmokeCaseResult {
            name: "signal_wakeup",
            passed: smoke_signal_wakeup(),
        },
        SmokeCaseResult {
            name: "independent_tasks",
            passed: smoke_independent_tasks(),
        },
        SmokeCaseResult {
            name: "linear_chain",
            passed: smoke_linear_chain(),
        },
        SmokeCaseResult {
            name: "diamond_dag",
            passed: smoke_diamond_dag(),
        },
        SmokeCaseResult {
            name: "store_visibility",
            passed: smoke_store_visibility(),
        },
        SmokeCaseResult {
            name: "access_rejection",
            passed: smoke_access_rejection(),
        },
        SmokeCaseResult {
            name: "refinement_e2e",
            passed: super::refinement::run_refinement_e2e(),
        },
    ];

    let mut passed = 0usize;
    for case in &cases {
        let status = if case.passed { "ok" } else { "FAILED" };
        println!("{:<20} {}", case.name, status);
        if case.passed {
            passed += 1;
        }
    }

    println!();
    println!(
        "passed {}/{} direct verified smoke cases",
        passed,
        cases.len()
    );

    if passed != cases.len() {
        process::exit(1);
    }
}

verus! {

#[verifier::external_body]
pub fn smoke_independent_tasks() -> (ok: bool) {
    let init_objs = vec![obj_id(10), obj_id(11), obj_id(12)];
    let mut rt = init_runtime(4, &init_objs);

    spawn(&mut rt, vec![(obj_id(10), seq_num(2))], move |_store| ((), vec![(obj_id(10), 100)]));
    spawn(&mut rt, vec![(obj_id(11), seq_num(2))], move |_store| ((), vec![(obj_id(11), 101)]));
    spawn(&mut rt, vec![(obj_id(12), seq_num(2))], move |_store| ((), vec![(obj_id(12), 102)]));

    let joined = rt.finish().len() == 3;
    let store = rt.store();
    let store_ok = store.read(&obj_id(10)) == Some(100) && store.read(&obj_id(11)) == Some(101)
        && store.read(&obj_id(12)) == Some(102);
    rt.into_pool(|pool| pool.shutdown());
    joined && store_ok
}

#[verifier::external_body]
pub fn smoke_mixed_initial_dependencies() -> (ok: bool) {
    let a = obj_id(1);
    let b = obj_id(2);
    let mut rt = init_runtime(1, &vec![a, b]);
    spawn(&mut rt, vec![(a, seq_num(2))], move |_| (0, vec![(a, 7)]));
    spawn(
        &mut rt,
        vec![(a, seq_num(3)), (b, seq_num(2))],
        move |view|
            {
                let value = view.get(a).expect("predecessor did not publish its write");
                (value, vec![(b, value + 1)])
            },
    );
    let passed = rt.finish() == vec![0, 7] && rt.store().read(&b) == Some(8);
    rt.into_pool(|pool| pool.shutdown());
    passed
}

#[verifier::external_body]
pub fn smoke_linear_chain() -> (ok: bool) {
    let obj = obj_id(42);
    let init_objs = vec![obj];
    let mut rt = init_runtime(4, &init_objs);

    let (release, wait) = std::sync::mpsc::channel();
    spawn(
        &mut rt,
        vec![(obj, seq_num(2))],
        move |_store|
            {
                wait.recv().expect("release first publisher");
                ((), vec![(obj, 1)])
            },
    );
    spawn(&mut rt, vec![(obj, seq_num(3))], move |_store| ((), vec![(obj, 2)]));
    spawn(&mut rt, vec![(obj, seq_num(4))], move |_store| ((), vec![(obj, 3)]));

    // Register the whole chain before the first publication.
    release.send(()).expect("first publisher is waiting");
    // `finish` closes registration, joins in log order, and collects the final permit.
    let store_ok = rt.finish().len() == 3 && rt.store().read(&obj) == Some(3);
    rt.into_pool(|pool| pool.shutdown());
    store_ok
}

#[verifier::external_body]
pub fn smoke_diamond_dag() -> (ok: bool) {
    let obj_a = obj_id(1);
    let obj_b = obj_id(2);
    let init_objs = vec![obj_a, obj_b];
    let mut rt = init_runtime(4, &init_objs);

    spawn(
        &mut rt,
        vec![(obj_a, seq_num(2)), (obj_b, seq_num(2))],
        move |_store| ((), vec![(obj_a, 10), (obj_b, 20)]),
    );
    spawn(&mut rt, vec![(obj_a, seq_num(3))], move |_store| ((), vec![(obj_a, 11)]));
    spawn(&mut rt, vec![(obj_b, seq_num(3))], move |_store| ((), vec![(obj_b, 21)]));
    spawn(
        &mut rt,
        vec![(obj_a, seq_num(4)), (obj_b, seq_num(4))],
        move |_store| ((), vec![(obj_a, 12), (obj_b, 22)]),
    );

    let joined = rt.finish().len() == 4;
    let store_ok = rt.store().read(&obj_a) == Some(12) && rt.store().read(&obj_b) == Some(22);
    rt.into_pool(|pool| pool.shutdown());
    joined && store_ok
}

#[verifier::external_body]
pub fn smoke_store_visibility() -> (ok: bool) {
    let obj = obj_id(7);
    let init_objs = vec![obj];
    let mut rt = init_runtime(4, &init_objs);

    spawn(&mut rt, vec![(obj, seq_num(2))], move |_store| (true, vec![(obj, 55)]));
    spawn(
        &mut rt,
        vec![(obj, seq_num(3))],
        move |read_store| (read_store.get(obj) == Some(55), vec![]),
    );
    spawn(
        &mut rt,
        vec![(obj, seq_num(4))],
        move |read_store| (read_store.get(obj) == Some(55), vec![(obj, 99)]),
    );
    let joined = rt.finish() == vec![true, true, true];
    let store_ok = rt.store().read(&obj) == Some(99);
    rt.into_pool(|pool| pool.shutdown());
    joined && store_ok
}

#[verifier::external_body]
pub fn smoke_access_rejection() -> (ok: bool) {
    let x = obj_id(81);
    let y = obj_id(82);
    let mut rt = init_runtime(2, &vec![x, y]);
    spawn(&mut rt, vec![(x, seq_num(2))], move |_| (None, vec![(y, 1)]));
    spawn(&mut rt, vec![(y, seq_num(2))], move |view| (view.get(x), vec![]));
    // The first rejected task panics its worker, and `finish` propagates the panic.
    let rejected = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| rt.finish())).is_err();
    let untouched = rt.store().read(&x).is_none() && rt.store().read(&y).is_none();
    rt.into_pool(|pool| pool.shutdown());
    rejected && untouched
}

/// A notification is retained whether it precedes or overlaps the waiter.
#[verifier::external_body]
fn smoke_signal_wakeup() -> bool {
    use crate::verified_rt::TrustedNotify;
    use std::sync::Arc;
    let ready = TrustedNotify::new(obj_id(0), seq_num(2));
    ready.notify_one();
    ready.wait();
    let signal = Arc::new(TrustedNotify::new(obj_id(0), seq_num(2)));
    let waiter_signal = signal.clone();
    let waiter = std::thread::spawn(move || waiter_signal.wait());
    signal.notify_one();
    waiter.join().is_ok()
}

/// A fresh cell with its capabilities and a matching permit to publish.
#[verifier::external_body]
fn new_test_cell() -> (
    crate::verified_rt::authority_cell::AuthorityCell,
    Tracked<crate::verified_rt::authority_protocol::AuthorityProtocol::publish_cap>,
    Tracked<crate::verified_rt::authority_protocol::AuthorityProtocol::take_cap>,
    Tracked<crate::framework::permissions::Permit>,
) {
    let tracked (_authority, permit) = crate::framework::permissions::init_obj_invariant(
        obj_id(0),
        seq_num(2),
        0,
    );
    let (cell, publish_cap, take_cap) = crate::verified_rt::authority_cell::AuthorityCell::new(
        obj_id(0),
        seq_num(2),
        Ghost(permit.auth_id),
    );
    (cell, publish_cap, take_cap, Tracked(permit))
}

} // verus!
/// Exercise the actual pool, including recovery after a joinable task panics.
#[verifier::external]
fn smoke_pool_contract() -> bool {
    use crate::verified_rt::TrustedPool;
    if std::panic::catch_unwind(|| TrustedPool::new(0)).is_ok() {
        return false;
    }
    let pool = TrustedPool::new(1);
    let failed = pool.submit(|| {
        crate::verified_rt::pool::LocalFuture::new(async {
            panic!("expected pool test panic");
            #[allow(unreachable_code)]
            0u64
        })
    });
    let rejected = failed.join().is_err();
    let handles: Vec<_> = (0..10u64)
        .map(|i| pool.submit(move || crate::verified_rt::pool::LocalFuture::new(async move { i })))
        .collect();
    let results: Result<Vec<_>, _> = handles.into_iter().map(|h| h.join()).collect();
    pool.shutdown();
    rejected && results == Ok((0..10u64).collect())
}

/// A waiting task must yield so its publisher can run on the same worker.
#[verifier::external]
fn smoke_async_handoff() -> bool {
    use crate::verified_rt::pool::LocalFuture;
    use crate::verified_rt::TrustedPool;
    use std::sync::atomic::{AtomicBool, Ordering};
    use std::sync::Arc;

    let pool = TrustedPool::new(1);
    let (cell, publish_cap, take_cap, permit) = new_test_cell();
    let cell = Arc::new(cell);
    let receiver = cell.clone();
    let started = Arc::new(AtomicBool::new(false));
    let waiting_started = started.clone();
    let waiting = pool.submit(move || {
        LocalFuture::new(async move {
            waiting_started.store(true, Ordering::SeqCst);
            let _ = receiver.wait_and_take(take_cap).await;
            7u64
        })
    });
    let publishing = pool.submit(move || {
        LocalFuture::new(async move {
            while !started.load(Ordering::SeqCst) {
                tokio::task::yield_now().await;
            }
            cell.publish_permit(publish_cap, permit);
        })
    });
    let result = waiting.join() == Ok(7) && publishing.join().is_ok();
    pool.shutdown();
    result
}

/// A wait that polls before publication stays pending, then completes after it.
#[verifier::external]
fn smoke_async_pending_wait() -> bool {
    use std::future::Future;
    use std::task::{Context, Poll, Waker};

    let (cell, publish_cap, take_cap, permit) = new_test_cell();
    let mut context = Context::from_waker(Waker::noop());
    let mut waiting = Box::pin(cell.wait_and_take(take_cap));
    if !matches!(waiting.as_mut().poll(&mut context), Poll::Pending) {
        return false;
    }
    cell.publish_permit(publish_cap, permit);
    matches!(waiting.as_mut().poll(&mut context), Poll::Ready(_))
}

/// A take with a clear ready bit panics, even with a forged `published` token.
/// Verus proves this branch unreachable, so only this case checks the guard.
#[verifier::external]
fn smoke_unpublished_take_panics() -> bool {
    let (cell, _publish_cap, take_cap, _permit) = new_test_cell();
    std::panic::catch_unwind(std::panic::AssertUnwindSafe(move || {
        let _ = cell.take_published(take_cap, Tracked::assume_new());
    }))
    .is_err()
}

/// Shutdown drains detached and dropped-handle tasks, including suspended futures.
#[verifier::external]
fn smoke_async_shutdown() -> bool {
    use crate::verified_rt::pool::LocalFuture;
    use crate::verified_rt::TrustedPool;
    use std::sync::atomic::{AtomicUsize, Ordering};
    use std::sync::Arc;

    let pool = TrustedPool::new(1);
    let done = Arc::new(AtomicUsize::new(0));
    for _ in 0..64 {
        let (cell, publish_cap, take_cap, permit) = new_test_cell();
        let cell = Arc::new(cell);
        let receiver = cell.clone();
        let done = done.clone();
        pool.submit_detached(move || {
            LocalFuture::new(async move {
                let _ = receiver.wait_and_take(take_cap).await;
                done.fetch_add(1, Ordering::SeqCst);
            })
        });
        drop(pool.submit(move || {
            LocalFuture::new(async move {
                cell.publish_permit(publish_cap, permit);
            })
        }));
    }
    pool.shutdown();
    done.load(Ordering::SeqCst) == 64
}

/// Waiters and publishers on different workers finish before a deadline.
/// This exercises the cross-thread `LocalSet` wakeup that assumptions A1 and A2 rely on.
#[verifier::external]
fn smoke_cross_worker_wakes() -> bool {
    use crate::verified_rt::TrustedPool;
    use std::time::Duration;

    let (done, finished) = std::sync::mpsc::channel();
    // A lost wakeup blocks a join forever, so the rounds run on another thread under a deadline.
    std::thread::spawn(move || {
        let pool = TrustedPool::new(4);
        let ok = (0..200).all(|_| cross_worker_round(&pool));
        pool.shutdown();
        let _ = done.send(ok);
    });
    finished.recv_timeout(Duration::from_secs(60)) == Ok(true)
}

/// Submit 16 waiters, then their publishers, and join them all.
#[verifier::external]
fn cross_worker_round(pool: &crate::verified_rt::TrustedPool) -> bool {
    use crate::verified_rt::pool::LocalFuture;
    use std::sync::Arc;

    let mut handles = Vec::new();
    let mut publishers = Vec::new();
    for _ in 0..16 {
        let (cell, publish_cap, take_cap, permit) = new_test_cell();
        let cell = Arc::new(cell);
        let waiter = cell.clone();
        handles.push(pool.submit(move || {
            LocalFuture::new(async move {
                let _ = waiter.wait_and_take(take_cap).await;
            })
        }));
        publishers.push((cell, publish_cap, permit));
    }
    // Queue publications after the waiters so most wakes cross workers.
    for (cell, publish_cap, permit) in publishers {
        handles.push(pool.submit(move || {
            LocalFuture::new(async move {
                cell.publish_permit(publish_cap, permit);
            })
        }));
    }
    handles.into_iter().all(|handle| handle.join().is_ok())
}

/// Repeated bursts wake idle receivers on the shared Crossbeam queue.
#[verifier::external]
fn smoke_pool_queue_wakeup() -> bool {
    use crate::verified_rt::pool::LocalFuture;
    use crate::verified_rt::TrustedPool;

    let pool = TrustedPool::new(4);
    for _ in 0..64 {
        let handles: Vec<_> = (0..8u64)
            .map(|value| pool.submit(move || LocalFuture::new(async move { value })))
            .collect();
        for (value, handle) in handles.into_iter().enumerate() {
            if handle.join() != Ok(value as u64) {
                return false;
            }
        }
        std::thread::sleep(std::time::Duration::from_millis(1));
    }
    pool.shutdown();
    true
}
