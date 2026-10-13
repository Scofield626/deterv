//! Counter workloads for the actual pessimistic and optimistic verified runtimes.
//! Setup, callbacks, timing, and value checks are benchmark code outside verification.
use super::runtime::{init_runtime, obj_id, seq_num, spawn_task, DirectStore};
use super::workload::calibrated_work;
use crate::framework::types::ObjId;
use crate::verified_optimistic_rt::{run_epoch, ReadView};
use crate::verified_rt::{InMemoryStore, TrustedPool};
use std::collections::HashMap;
use std::time::Instant;
use vstd::prelude::*;

fn increment(
    request: &[(u64, u64)],
    spin_iters: u64,
    mut read: impl FnMut(&ObjId) -> Option<u64>,
) -> ((), Vec<(ObjId, u64)>) {
    calibrated_work(spin_iters);
    let writes = request
        .iter()
        .map(|(id, _)| {
            let object = obj_id(*id);
            let next = read(&object).unwrap_or(0) + 1;
            (object, next)
        })
        .collect();
    ((), writes)
}

fn check_counters(store: &DirectStore, requests: &[Vec<(u64, u64)>]) {
    let mut expected = HashMap::<u64, u64>::new();
    for request in requests {
        for (id, _) in request {
            *expected.entry(*id).or_default() += 1;
        }
    }
    for (id, value) in expected {
        assert_eq!(store.read(&obj_id(id)), Some(value), "counter {id}");
    }
}

pub(crate) fn run_optimistic_round(
    workers: usize,
    spin_iters: u64,
    requests: &[Vec<(u64, u64)>],
) -> f64 {
    let pool = TrustedPool::new(workers);
    let store = InMemoryStore::new();
    let start = Instant::now();
    let tasks = requests
        .iter()
        .cloned()
        .map(|request| {
            move |view: &mut ReadView<InMemoryStore<u64>>| {
                increment(&request, spin_iters, |object| view.get(*object))
            }
        })
        .collect();
    let output = run_epoch(store, &pool, tasks).expect("optimistic epoch failed");
    let elapsed = start.elapsed().as_secs_f64();
    pool.shutdown();
    assert_eq!(output.results.len(), requests.len());
    check_counters(&output.store, requests);
    requests.len() as f64 / elapsed
}

verus! {

#[verifier::external_body]
pub(crate) fn run_pessimistic_round(
    workers: usize,
    spin_iters: u64,
    touched_objs: &Vec<u64>,
    requests: &Vec<Vec<(u64, u64)>>,
) -> (throughput: f64)
    requires
        workers > 0,
{
    let init_objs: Vec<ObjId> = touched_objs.iter().map(|id| obj_id(*id)).collect();
    let (pool, store, vdc, Tracked(mut vdc_state), Tracked(authorities)) = init_runtime(
        workers,
        &init_objs,
    );
    let mut handles = Vec::with_capacity(requests.len());
    let start = Instant::now();
    for request in requests.iter().cloned() {
        let obj_versions = request.iter().map(|(id, seq)| (obj_id(*id), seq_num(*seq))).collect();
        handles.push(
            spawn_task(
                &pool,
                store.clone(),
                vdc.clone(),
                obj_versions,
                Tracked(&mut vdc_state),
                Tracked(&authorities),
                move |view| increment(&request, spin_iters, |object| view.read(object)),
            ),
        );
    }
    for handle in handles {
        handle.join().expect("pessimistic counter task failed");
    }
    let elapsed = start.elapsed().as_secs_f64();
    pool.shutdown();
    check_counters(&store, requests);
    requests.len() as f64 / elapsed
}

} // verus!
