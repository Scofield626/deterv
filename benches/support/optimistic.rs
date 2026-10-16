//! Optimistic adapters for the existing offered-load comparison.
//! Timing and workload setup remain outside Verus verification.
use super::workload::{calibrated_work, spin_until, summarize, RoundStats};
use crate::framework::store::StoreHandle;
use crate::framework::types::ObjId;
use crate::framework::versioned_store::InMemoryVersionedStore;
use crate::unverified_rt;
use crate::verified_optimistic_rt::{run_epoch, ReadView};
use crate::verified_rt::{InMemoryStore, TrustedPool};
use std::time::Instant;

// The existing workload declares every key as an access that advances its version.
// Record those reads and writes for optimistic validation; no application payload is needed.
fn execute<O>(
    request: &[(u64, u64)],
    spin_iters: u64,
    object: impl Fn(u64) -> O,
    mut read: impl FnMut(&O),
) -> Vec<(O, ())> {
    let writes = request
        .iter()
        .map(|(id, _)| {
            let object = object(*id);
            read(&object);
            (object, ())
        })
        .collect();
    calibrated_work(spin_iters);
    writes
}

pub fn run_round_verified_optimistic(
    workers: usize,
    spin_iters: u64,
    lat_stride: u64,
    requests: &[Vec<(u64, u64)>],
    arrivals_ns: &[u64],
) -> RoundStats {
    let pool = TrustedPool::new(workers);
    let store = StoreHandle::new_versioned(InMemoryVersionedStore::new());
    let stride = lat_stride.max(1) as usize;
    let start = Instant::now();
    let tasks = requests
        .iter()
        .cloned()
        .zip(arrivals_ns.iter().copied())
        .enumerate()
        .map(|(index, (request, arrival))| {
            move |view: &ReadView<InMemoryVersionedStore<()>>| {
                // Epoch APIs accept a fixed batch. Gate execution on the original arrival time.
                spin_until(start, arrival);
                let writes = execute(
                    &request,
                    spin_iters,
                    |id| ObjId { id },
                    |object| {
                        view.get(*object);
                    },
                );
                let latency = (index % stride == 0)
                    .then(|| (start.elapsed().as_nanos() as u64).saturating_sub(arrival));
                (latency, writes)
            }
        })
        .collect();
    let output = run_epoch(store, &pool, tasks).expect("verified optimistic epoch failed");
    pool.shutdown();
    let wall = start.elapsed();
    assert_eq!(output.results.len(), requests.len());
    // Retries replace their latency result, so discarded executions do not enter the sample.
    summarize(
        output.results.into_iter().flatten().collect(),
        requests.len(),
        wall,
    )
}

// Reuse the existing store implementation across the two object-ID types.
impl unverified_rt::CommitStore for InMemoryStore<()> {
    type Value = ();

    fn store_read(&self, object: &unverified_rt::ObjId) -> Option<()> {
        crate::framework::store::CommitStore::store_read(self, &ObjId { id: object.id })
    }

    fn store_apply(&self, task_id: u64, writes: &[(unverified_rt::ObjId, ())]) {
        for (object, ()) in writes {
            crate::framework::store::CommitStore::store_apply(
                self,
                task_id,
                &[(ObjId { id: object.id }, ())],
            );
        }
    }
}

pub fn run_round_unverified_optimistic(
    workers: usize,
    spin_iters: u64,
    lat_stride: u64,
    requests: &[Vec<(u64, u64)>],
    arrivals_ns: &[u64],
) -> RoundStats {
    use unverified_rt::optimistic::{OptimisticRuntime, ReadView};
    use unverified_rt::ObjId;

    let rt = tokio::runtime::Builder::new_current_thread()
        .build()
        .unwrap();
    let mut runtime = OptimisticRuntime::new(InMemoryStore::new(), workers.try_into().unwrap());
    let stride = lat_stride.max(1) as usize;
    let start = Instant::now();
    let tasks = requests
        .iter()
        .cloned()
        .zip(arrivals_ns.iter().copied())
        .enumerate()
        .map(|(index, (request, arrival))| {
            move |view: &mut ReadView<'_, InMemoryStore<()>>| {
                spin_until(start, arrival);
                let writes = execute(&request, spin_iters, ObjId::new, |object| {
                    view.get(*object);
                });
                let latency = (index % stride == 0)
                    .then(|| (start.elapsed().as_nanos() as u64).saturating_sub(arrival));
                (latency, writes)
            }
        })
        .collect();
    let output = rt
        .block_on(runtime.run_epoch(tasks))
        .expect("unverified optimistic epoch failed");
    let wall = start.elapsed();
    assert_eq!(output.results.len(), requests.len());
    summarize(
        output.results.into_iter().flatten().collect(),
        requests.len(),
        wall,
    )
}
