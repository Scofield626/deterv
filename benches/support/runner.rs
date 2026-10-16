//! Scheduling and counter benchmarks over the actual runtime implementations.
use super::runtime::{init_runtime, obj_id, seq_num, spawn_task};
use super::workload::{calibrated_work, spin_until, CachePadded, Completion};
use crate::framework::store::StoreHandle;
use crate::framework::types::{ObjId, SeqNum};
use crate::framework::versioned_store::InMemoryVersionedStore;
use crate::unverified_rt;
use crate::verified_optimistic_rt::{run_epoch, ReadView};
use crate::verified_rt::{self, TaskHandle, TaskSpec};
use std::collections::HashMap;
use std::sync::Arc;
use std::time::Instant;
use std::vec::Vec;
use vstd::prelude::*;

// All counter runners execute this callback, including optimistic retries.
fn increment<O>(
    request: &[(u64, u64)],
    spin_iters: u64,
    object: impl Fn(u64) -> O,
    mut read: impl FnMut(&O) -> Option<u64>,
) -> ((), Vec<(O, u64)>) {
    calibrated_work(spin_iters);
    let writes = request
        .iter()
        .map(|(id, _)| {
            let object = object(*id);
            let next = read(&object).unwrap_or(0) + 1;
            (object, next)
        })
        .collect();
    ((), writes)
}

fn check_counters(requests: &[Vec<(u64, u64)>], mut read: impl FnMut(u64) -> Option<u64>) {
    let mut expected = HashMap::<u64, u64>::new();
    for request in requests {
        for (id, _) in request {
            *expected.entry(*id).or_default() += 1;
        }
    }
    for (id, value) in expected {
        assert_eq!(read(id), Some(value), "counter {id}");
    }
}

/// Run one optimistic epoch with the same counter work as the pessimistic runner.
/// Harness setup, callbacks, timing, and value checks are outside verification.
pub(crate) fn run_optimistic_round(
    workers: usize,
    spin_iters: u64,
    requests: &[Vec<(u64, u64)>],
) -> f64 {
    let pool = verified_rt::TrustedPool::new(workers);
    let store = StoreHandle::new_versioned(InMemoryVersionedStore::new());
    let start = Instant::now();
    let tasks = requests
        .iter()
        .cloned()
        .map(|request| {
            move |view: &ReadView<InMemoryVersionedStore<u64>>| {
                increment(&request, spin_iters, obj_id, |object| view.get(*object))
            }
        })
        .collect();
    let output = run_epoch(store, &pool, tasks).expect("optimistic epoch failed");
    let elapsed = start.elapsed().as_secs_f64();
    pool.shutdown();
    assert_eq!(output.results.len(), requests.len());
    check_counters(requests, |id| output.store.read(&obj_id(id)).0);
    requests.len() as f64 / elapsed
}

// Reuse the pessimistic store; only the two runtimes' object-ID types differ.
impl unverified_rt::CommitStore for verified_rt::InMemoryStore<u64> {
    type Value = u64;

    fn store_read(&self, object: &unverified_rt::ObjId) -> Option<u64> {
        crate::framework::store::CommitStore::store_read(self, &obj_id(object.id))
    }

    fn store_apply(&self, task_id: u64, writes: &[(unverified_rt::ObjId, u64)]) {
        for (object, value) in writes {
            crate::framework::store::CommitStore::store_apply(
                self,
                task_id,
                &[(obj_id(object.id), *value)],
            );
        }
    }
}

pub(crate) fn run_unverified_optimistic_round(
    workers: usize,
    spin_iters: u64,
    requests: &[Vec<(u64, u64)>],
) -> f64 {
    use unverified_rt::optimistic::{OptimisticRuntime, ReadView};
    use unverified_rt::{CommitStore, ObjId};

    let rt = tokio::runtime::Builder::new_current_thread()
        .build()
        .unwrap();
    let mut runtime = OptimisticRuntime::new(
        verified_rt::InMemoryStore::<u64>::new(),
        workers.try_into().unwrap(),
    );
    let start = Instant::now();
    let tasks = requests
        .iter()
        .cloned()
        .map(|request| {
            move |view: &mut ReadView<'_, verified_rt::InMemoryStore<u64>>| {
                increment(&request, spin_iters, ObjId::new, |object| view.get(*object))
            }
        })
        .collect();
    let output = rt
        .block_on(runtime.run_epoch(tasks))
        .expect("unverified optimistic epoch failed");
    let elapsed = start.elapsed().as_secs_f64();
    assert_eq!(output.results.len(), requests.len());
    check_counters(requests, |id| runtime.store().store_read(&ObjId::new(id)));
    requests.len() as f64 / elapsed
}

verus! {

#[verifier::external_body]
pub(crate) fn run_throughput_round(
    workers: usize,
    spin_iters: u64,
    touched_objs: &Vec<u64>,
    requests: &Vec<Vec<(u64, u64)>>,
    counters: bool,
) -> (throughput: f64)
    requires
        workers > 0,
{
    let init_objs: Vec<ObjId> = touched_objs.iter().map(|obj| obj_id(*obj)).collect();
    let (pool, store, mut vdc, Tracked(mut vdc_state), Tracked(authorities)) = init_runtime(
        workers,
        &init_objs,
    );
    let mut handles: Vec<TaskHandle<()>> = Vec::with_capacity(requests.len());

    let start = Instant::now();

    for request in requests {
        let obj_versions: Vec<(ObjId, SeqNum)> = request.iter().map(
            |(obj, seq)| (obj_id(*obj), seq_num(*seq)),
        ).collect();
        let request = if counters {
            request.clone()
        } else {
            Vec::new()
        };
        let handle = spawn_task(
            &pool,
            store.clone(),
            &mut vdc,
            obj_versions,
            Tracked(&mut vdc_state),
            Tracked(&authorities),
            move |view|
                {
                    if counters {
                        increment(&request, spin_iters, obj_id, |object| view.read(object))
                    } else {
                        calibrated_work(spin_iters);
                        ((), Vec::new())
                    }
                },
        );
        handles.push(handle);
    }

    for handle in handles {
        handle.join().expect("verified throughput task panicked");
    }

    let elapsed = start.elapsed().as_secs_f64();
    pool.shutdown();
    if counters {
        check_counters(requests, |id| store.read(&obj_id(id)));
    }
    requests.len() as f64 / elapsed
}

/// Replay `requests` through the real verified runtime under an OPEN-LOOP
/// Poisson arrival schedule (`arrivals_ns` = cumulative ns offsets). The
/// dispatcher spins until each scheduled arrival before submitting, emulating
/// the client's offered load. Per-task latency is measured from the SCHEDULED
/// arrival time to work completion (coordinated-omission-free), so a system
/// that cannot keep up shows growing tails rather than hiding the backlog.
///
/// Returns `(per_task_latencies_ns, wall_nanos)`; the caller turns these into
/// percentiles via `bench_support::summarize`.
#[verifier::external_body]
pub fn run_round_verified(
    workers: usize,
    spin_iters: u64,
    lat_stride: u64,
    touched_objs: &Vec<u64>,
    requests: &Vec<Vec<(u64, u64)>>,
    arrivals_ns: &Vec<u64>,
) -> (out: (Vec<u64>, u64))
    requires
        workers > 0,
{
    let init_objs: Vec<ObjId> = touched_objs.iter().map(|obj| obj_id(*obj)).collect();
    let (pool, store, mut vdc, Tracked(mut vdc_state), Tracked(authorities)) = init_runtime(
        workers,
        &init_objs,
    );
    // L1: detached submit. No per-task result channel / handle Vec; instead a
    // single shared barrier the task bodies count down.
    let completion = Arc::new(Completion::new(requests.len()));

    // Latency is SAMPLED: only every `lat_stride`-th task records its latency,
    // into its own padded slot. This keeps the worker-side store off the hot
    // path for the vast majority of tasks and avoids false sharing, so the
    // measurement does not throttle throughput. `summarize` reads the sample.
    let stride = if lat_stride == 0 {
        1
    } else {
        lat_stride as usize
    };
    let n_samples = requests.len() / stride + 1;
    let latencies: Arc<Vec<CachePadded>> = Arc::new(
        (0..n_samples).map(|_| CachePadded::new()).collect(),
    );

    let start = Instant::now();

    let mut idx: usize = 0;
    for request in requests {
        // Pace this submission to the Poisson arrival schedule.
        spin_until(start, arrivals_ns[idx]);
        let sched = arrivals_ns[idx];

        let obj_versions: Vec<(ObjId, SeqNum)> = request.iter().map(
            |(obj, seq)| (obj_id(*obj), seq_num(*seq)),
        ).collect();

        // Only sampled tasks carry the latency-recording closure capture.
        let sample = idx % stride == 0;
        let lat = if sample {
            Some((latencies.clone(), idx / stride))
        } else {
            None
        };
        let completion_body = completion.clone();
        let task_spec = TaskSpec::try_new(obj_versions).expect("invalid direct verified task spec");
        let task = vdc.next_task_id_with_state(Tracked(&mut vdc_state)).expect(
            "task IDs exhausted",
        );
        verified_rt::spawn_task_detached(
            &pool,
            store.clone(),
            &mut vdc,
            task_spec,
            task,
            Tracked(&mut vdc_state),
            Tracked(&authorities),
            move |_store|
                {
                    calibrated_work(spin_iters);
                    if let Some((lat, slot)) = lat {
                        let done = start.elapsed().as_nanos() as u64;
                        lat[slot].store(done.saturating_sub(sched));
                    }
                    completion_body.complete_one();
                    ((), Vec::new())
                },
        );
        idx += 1;
    }

    completion.wait();

    // Drain commit and publication as well as task bodies before stopping the timer.
    pool.shutdown();
    let wall = start.elapsed();

    let latencies_ns: Vec<u64> = latencies.iter().map(|a| a.load()).collect();
    (latencies_ns, wall.as_nanos() as u64)
}

} // verus!
