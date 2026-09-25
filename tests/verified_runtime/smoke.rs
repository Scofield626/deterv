// Copyright (c) Mysten Labs, Inc.
// SPDX-License-Identifier: Apache-2.0
use std::process;

use super::runtime::{init_runtime, obj_id, seq_num, spawn_task};
use vstd::prelude::*;

pub struct SmokeCaseResult {
    pub name: &'static str,
    pub passed: bool,
}

pub fn run_smoke_cli() {
    let cases = [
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
    let (pool, store, vdc, Tracked(mut vdc_state), Tracked(mut conc_state)) = init_runtime(
        4,
        &init_objs,
    );

    let h1 = spawn_task(
        &pool,
        store.clone(),
        vdc.clone(),
        vec![(obj_id(10), seq_num(2))],
        Tracked(&mut vdc_state),
        Tracked(&mut conc_state),
        move |_store| ((), vec![(obj_id(10), 100)]),
    );
    let h2 = spawn_task(
        &pool,
        store.clone(),
        vdc.clone(),
        vec![(obj_id(11), seq_num(2))],
        Tracked(&mut vdc_state),
        Tracked(&mut conc_state),
        move |_store| ((), vec![(obj_id(11), 101)]),
    );
    let h3 = spawn_task(
        &pool,
        store.clone(),
        vdc.clone(),
        vec![(obj_id(12), seq_num(2))],
        Tracked(&mut vdc_state),
        Tracked(&mut conc_state),
        move |_store| ((), vec![(obj_id(12), 102)]),
    );

    let joined = h1.join().is_ok() && h2.join().is_ok() && h3.join().is_ok();
    let store_ok = store.read(&obj_id(10)) == Some(100) && store.read(&obj_id(11)) == Some(101)
        && store.read(&obj_id(12)) == Some(102);
    pool.shutdown();
    joined && store_ok
}

#[verifier::external_body]
pub fn smoke_linear_chain() -> (ok: bool) {
    let obj = obj_id(42);
    let init_objs = vec![obj];
    let (pool, store, vdc, Tracked(mut vdc_state), Tracked(mut conc_state)) = init_runtime(
        4,
        &init_objs,
    );

    let h1 = spawn_task(
        &pool,
        store.clone(),
        vdc.clone(),
        vec![(obj, seq_num(2))],
        Tracked(&mut vdc_state),
        Tracked(&mut conc_state),
        move |_store| ((), vec![(obj, 1)]),
    );
    let h2 = spawn_task(
        &pool,
        store.clone(),
        vdc.clone(),
        vec![(obj, seq_num(3))],
        Tracked(&mut vdc_state),
        Tracked(&mut conc_state),
        move |_store| ((), vec![(obj, 2)]),
    );
    let h3 = spawn_task(
        &pool,
        store.clone(),
        vdc.clone(),
        vec![(obj, seq_num(4))],
        Tracked(&mut vdc_state),
        Tracked(&mut conc_state),
        move |_store| ((), vec![(obj, 3)]),
    );

    let joined = h1.join().is_ok() && h2.join().is_ok() && h3.join().is_ok();
    let store_ok = store.read(&obj) == Some(3);
    pool.shutdown();
    joined && store_ok
}

#[verifier::external_body]
pub fn smoke_diamond_dag() -> (ok: bool) {
    let obj_a = obj_id(1);
    let obj_b = obj_id(2);
    let init_objs = vec![obj_a, obj_b];
    let (pool, store, vdc, Tracked(mut vdc_state), Tracked(mut conc_state)) = init_runtime(
        4,
        &init_objs,
    );

    let t1 = spawn_task(
        &pool,
        store.clone(),
        vdc.clone(),
        vec![(obj_a, seq_num(2)), (obj_b, seq_num(2))],
        Tracked(&mut vdc_state),
        Tracked(&mut conc_state),
        move |_store| ((), vec![(obj_a, 10), (obj_b, 20)]),
    );
    let t2 = spawn_task(
        &pool,
        store.clone(),
        vdc.clone(),
        vec![(obj_a, seq_num(3))],
        Tracked(&mut vdc_state),
        Tracked(&mut conc_state),
        move |_store| ((), vec![(obj_a, 11)]),
    );
    let t3 = spawn_task(
        &pool,
        store.clone(),
        vdc.clone(),
        vec![(obj_b, seq_num(3))],
        Tracked(&mut vdc_state),
        Tracked(&mut conc_state),
        move |_store| ((), vec![(obj_b, 21)]),
    );
    let t4 = spawn_task(
        &pool,
        store.clone(),
        vdc.clone(),
        vec![(obj_a, seq_num(4)), (obj_b, seq_num(4))],
        Tracked(&mut vdc_state),
        Tracked(&mut conc_state),
        move |_store| ((), vec![(obj_a, 12), (obj_b, 22)]),
    );

    let joined = t1.join().is_ok() && t2.join().is_ok() && t3.join().is_ok() && t4.join().is_ok();
    let store_ok = store.read(&obj_a) == Some(12) && store.read(&obj_b) == Some(22);
    pool.shutdown();
    joined && store_ok
}

#[verifier::external_body]
pub fn smoke_store_visibility() -> (ok: bool) {
    let obj = obj_id(7);
    let init_objs = vec![obj];
    let (pool, store, vdc, Tracked(mut vdc_state), Tracked(mut conc_state)) = init_runtime(
        4,
        &init_objs,
    );

    let t1 = spawn_task(
        &pool,
        store.clone(),
        vdc.clone(),
        vec![(obj, seq_num(2))],
        Tracked(&mut vdc_state),
        Tracked(&mut conc_state),
        move |_store| ((), vec![(obj, 55)]),
    );
    let t2 = spawn_task(
        &pool,
        store.clone(),
        vdc.clone(),
        vec![(obj, seq_num(3))],
        Tracked(&mut vdc_state),
        Tracked(&mut conc_state),
        move |read_store|
            {
                let observed = read_store.read(&obj) == Some(55);
                (observed, vec![])
            },
    );

    let t3 = spawn_task(
        &pool,
        store.clone(),
        vdc.clone(),
        vec![(obj, seq_num(4))],
        Tracked(&mut vdc_state),
        Tracked(&mut conc_state),
        move |read_store| (read_store.read(&obj) == Some(55), vec![(obj, 99)]),
    );
    let first_ok = t1.join().is_ok();
    let second_ok = match t2.join() {
        Ok(result) => result,
        Err(_) => false,
    };
    let third_ok = t3.join() == Ok(true);
    let store_ok = store.read(&obj) == Some(99);
    pool.shutdown();
    first_ok && second_ok && third_ok && store_ok
}

#[verifier::external_body]
pub fn smoke_access_rejection() -> (ok: bool) {
    let x = obj_id(81);
    let y = obj_id(82);
    let (pool, store, vdc, Tracked(mut state), Tracked(mut conc)) = init_runtime(2, &vec![x, y]);
    let writer = spawn_task(
        &pool,
        store.clone(),
        vdc.clone(),
        vec![(x, seq_num(2))],
        Tracked(&mut state),
        Tracked(&mut conc),
        move |_| ((), vec![(y, 1)]),
    );
    let reader = spawn_task(
        &pool,
        store.clone(),
        vdc.clone(),
        vec![(y, seq_num(2))],
        Tracked(&mut state),
        Tracked(&mut conc),
        move |view| (view.read(&x), vec![]),
    );
    let rejected = writer.join().is_err() && reader.join().is_err();
    let untouched = store.read(&x).is_none() && store.read(&y).is_none();
    pool.shutdown();
    rejected && untouched
}

/// Exercise the actual pool, including recovery after a joinable task panics.
#[verifier::external_body]
fn smoke_pool_contract() -> bool {
    use crate::verified_rt::TrustedPool;
    if std::panic::catch_unwind(|| TrustedPool::new(0)).is_ok() {
        return false;
    }
    let pool = TrustedPool::new(1);
    let failed = pool.submit(|| -> u64 { panic!("expected pool test panic") });
    let rejected = failed.join().is_err();
    let handles: Vec<_> = (0..10u64).map(|i| pool.submit(move || i)).collect();
    let results: Result<Vec<_>, _> = handles.into_iter().map(|h| h.join()).collect();
    pool.shutdown();
    rejected && results == Ok((0..10u64).collect())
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

} // verus!
