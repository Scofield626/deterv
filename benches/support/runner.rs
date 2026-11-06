//! Benchmark scheduling over the actual verified runtime.
use super::runtime::{init_runtime, obj_id, seq_num, spawn_task, DirectStore, Reader, Unchecked};
use super::workload::{calibrated_work, spin_until, CachePadded, Completion};
use crate::framework::types::{ObjId, SeqNum};
use crate::verified_rt::{InMemoryStore, Runtime, TaskHandle, TaskSpec, TrustedPool};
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
    let mut rt = init_runtime(workers, &init_objs);
    let mut handles: Vec<TaskHandle<InMemoryStore<u64>, ()>> = Vec::with_capacity(requests.len());

    let start = Instant::now();

    for request in requests {
        let obj_versions: Vec<(ObjId, SeqNum)> = request.iter().map(
            |(obj, seq)| (obj_id(*obj), seq_num(*seq)),
        ).collect();
        let handle = spawn_task(
            &mut rt,
            obj_versions,
            move |_store|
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
        rt.join(handle).expect("verified throughput task panicked");
    }

    let elapsed = start.elapsed().as_secs_f64();
    rt.into_pool(|pool| pool.shutdown());
    requests.len() as f64 / elapsed
}

/// Replay `requests` through the real verified runtime under an OPEN-LOOP
/// Poisson arrival schedule (`arrivals_ns` = cumulative ns offsets). The
/// dispatcher spins until each scheduled arrival before submitting, emulating
/// the client's offered load. Per-task latency is measured from the SCHEDULED
/// arrival time to work completion (coordinated-omission-free), so a system
/// that cannot keep up shows growing tails rather than hiding the backlog.
///
/// `make_body(i)` builds request `i`'s store access, run before the calibrated work.
/// Returns `(per_task_latencies_ns, wall_nanos, final_store)`; the caller turns
/// latencies into percentiles via `bench_support::summarize`.
#[verifier::external_body]
pub fn run_round_verified<M, B>(
    workers: usize,
    spin_iters: u64,
    lat_stride: u64,
    touched_objs: &Vec<u64>,
    requests: &Vec<Vec<(u64, u64)>>,
    arrivals_ns: &Vec<u64>,
    mut make_body: M,
) -> (out: (Vec<u64>, u64, Arc<DirectStore>)) where
    M: FnMut(usize) -> B,
    B: Fn(&mut Reader<u64>) -> Vec<(ObjId, u64)> + Send + 'static,
    requires
        workers > 0,
{
    let init_objs: Vec<ObjId> = touched_objs.iter().map(|obj| obj_id(*obj)).collect();
    let store = Arc::new(DirectStore::new(InMemoryStore::new()));
    let mut rt = Runtime::new(TrustedPool::new(workers), store.clone(), &init_objs);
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

    // Access sets are built before timing; validating them is the runtime's cost.
    let mut specs = requests.iter().map(
        |request| request.iter().map(|(obj, seq)| (obj_id(*obj), seq_num(*seq))).collect(),
    ).collect::<Vec<Vec<(ObjId, SeqNum)>>>().into_iter();

    let start = Instant::now();

    let mut idx: usize = 0;
    while let Some(obj_versions) = specs.next() {
        // Pace this submission to the Poisson arrival schedule.
        spin_until(start, arrivals_ns[idx]);
        let sched = arrivals_ns[idx];

        // Only sampled tasks carry the latency-recording closure capture.
        let sample = idx % stride == 0;
        let lat = if sample {
            Some((latencies.clone(), idx / stride))
        } else {
            None
        };
        let completion_body = completion.clone();
        let body = make_body(idx);
        let task_spec = TaskSpec::try_new(obj_versions).expect("invalid direct verified task spec");
        let task = rt.next_task_id().expect("task IDs exhausted");
        rt.spawn_detached(
            task_spec,
            task,
            Unchecked(
                move |reader: &mut Reader<u64>|
                    {
                        let writes = body(reader);
                        calibrated_work(spin_iters);
                        if let Some((lat, slot)) = &lat {
                            let done = start.elapsed().as_nanos() as u64;
                            lat[*slot].store(done.saturating_sub(sched));
                        }
                        completion_body.complete_one();
                        ((), writes)
                    },
            ),
        );
        idx += 1;
    }

    completion.wait();

    // Drain commit and publication as well as task bodies before stopping the timer.
    let wall = rt.into_pool(
        |pool|
            {
                pool.shutdown();
                start.elapsed()
            },
    );

    let latencies_ns: Vec<u64> = latencies.iter().map(|a| a.load()).collect();
    (latencies_ns, wall.as_nanos() as u64, store)
}

} // verus!
