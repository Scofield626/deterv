//! Benchmark scheduling over the actual verified runtime.
use super::runtime::{init_runtime, obj_id, seq_num, spawn_task};
use super::workload::{calibrated_work, spin_until, CachePadded, Completion};
use crate::framework::store::TaskStore;
use crate::framework::types::{ObjId, SeqNum};
use crate::verified_rt::{self, InMemoryStore, TaskHandle, TaskSpec};
use std::sync::Arc;
use std::time::Instant;
use std::vec::Vec;
use vstd::prelude::*;

verus! {

#[verifier::external_body]
pub(crate) fn run_throughput_round(
    workers: usize,
    spin_iters: u64,
    touched_objs: &Vec<u64>,
    requests: &Vec<Vec<(u64, u64)>>,
) -> (throughput: f64)
    requires
        workers > 0,
{
    let init_objs: Vec<ObjId> = touched_objs.iter().map(|obj| obj_id(*obj)).collect();
    let (pool, store, vdc, Tracked(mut vdc_state), Tracked(mut conc_state)) = init_runtime(
        workers,
        &init_objs,
    );
    let mut handles: Vec<TaskHandle<(), u64>> = Vec::with_capacity(requests.len());

    let start = Instant::now();

    for request in requests {
        let obj_versions: Vec<(ObjId, SeqNum)> = request.iter().map(
            |(obj, seq)| (obj_id(*obj), seq_num(*seq)),
        ).collect();
        let handle = spawn_task(
            &pool,
            store.clone(),
            vdc.clone(),
            obj_versions,
            Tracked(&mut vdc_state),
            Tracked(&mut conc_state),
            move |_store: &TaskStore<InMemoryStore<u64>>|
                {
                    for _ in std::iter::repeat_n((), spin_iters as usize) {
                        std::hint::spin_loop();
                    }
                    ((), Vec::new())
                },
        );
        handles.push(handle);
    }

    for handle in handles {
        handle.join().expect("verified throughput task panicked");
    }

    let elapsed = start.elapsed().as_secs_f64();
    pool.shutdown();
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
    let (pool, store, vdc, Tracked(mut vdc_state), Tracked(mut conc_state)) = init_runtime(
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
    let n_samples = requests.len().div_ceil(stride);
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
            vdc.clone(),
            task_spec,
            task,
            Tracked(&mut vdc_state),
            Tracked(&mut conc_state),
            move |_store: &TaskStore<InMemoryStore<u64>>|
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
