//! Optimistic adapters for the existing offered-load comparison.
//! Timing and workload setup remain outside Verus verification.
use super::workload::{calibrated_work, spin_until, summarize, RoundStats};
use crate::framework::store::StoreHandle;
use crate::framework::types::ObjId;
use crate::unverified_rt;
use crate::verified_optimistic_rt::{run_epoch, InMemoryOptimisticStore, ReadView};
use crate::verified_rt::TrustedPool;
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

/// An epoch API takes a fixed batch, so each epoch starts after its last request arrives.
/// Latency runs from a request's arrival until its epoch returns results.
fn run_epochs<T>(
    lat_stride: u64,
    epoch_size: usize,
    requests: &[Vec<(u64, u64)>],
    arrivals_ns: &[u64],
    mut prepare: impl FnMut(&[Vec<(u64, u64)>]) -> T,
    mut run: impl FnMut(T),
) -> RoundStats {
    let start = Instant::now();
    let mut done_ns = Vec::with_capacity(requests.len().div_ceil(epoch_size));
    for (requests, arrivals_ns) in requests
        .chunks(epoch_size)
        .zip(arrivals_ns.chunks(epoch_size))
    {
        let tasks = prepare(requests);
        spin_until(start, *arrivals_ns.last().unwrap());
        run(tasks);
        done_ns.push(start.elapsed().as_nanos() as u64);
    }
    let wall = start.elapsed();
    let latencies = arrivals_ns
        .iter()
        .enumerate()
        .step_by(lat_stride.max(1) as usize)
        .map(|(index, arrival)| done_ns[index / epoch_size] - arrival)
        .collect();
    summarize(latencies, requests.len(), wall)
}

pub fn run_round_verified_optimistic(
    objects: usize,
    workers: usize,
    spin_iters: u64,
    lat_stride: u64,
    epoch_size: usize,
    requests: &[Vec<(u64, u64)>],
    arrivals_ns: &[u64],
) -> RoundStats {
    let pool = TrustedPool::new(workers);
    let mut store = Some(StoreHandle::new_optimistic(
        InMemoryOptimisticStore::with_capacity(objects),
    ));
    // run_epoch requires an empty epoch-local committed store and leaves it empty on success.
    let mut epoch_local_committed = StoreHandle::new_optimistic(InMemoryOptimisticStore::new());
    let stats = run_epochs(
        lat_stride,
        epoch_size,
        requests,
        arrivals_ns,
        |requests| {
            requests
                .iter()
                .cloned()
                .map(|request| {
                    move |view: &mut ReadView<InMemoryOptimisticStore<()>>| {
                        let writes = execute(
                            &request,
                            spin_iters,
                            |id| ObjId { id },
                            |object| {
                                view.get(*object);
                            },
                        );
                        ((), writes)
                    }
                })
                .collect::<Vec<_>>()
        },
        |tasks| {
            let output = run_epoch(
                store.take().unwrap(),
                &mut epoch_local_committed,
                &pool,
                tasks,
            )
            .expect("verified optimistic epoch failed");
            store = Some(output.into_store());
        },
    );
    pool.shutdown();
    stats
}

// Reuse the existing store implementation across the two object-ID types.
impl unverified_rt::CommitStore for InMemoryOptimisticStore<()> {
    type Value = ();

    fn store_read(&self, object: &unverified_rt::ObjId) -> Option<()> {
        crate::framework::store::CommitStore::store_read(self, &ObjId { id: object.id })
    }

    fn store_apply(&self, task_id: unverified_rt::TaskID, writes: &[(unverified_rt::ObjId, ())]) {
        for (object, ()) in writes {
            crate::framework::store::CommitStore::store_apply(
                self,
                task_id,
                &[(ObjId { id: object.id }, ())],
            );
        }
    }
}

impl unverified_rt::OptimisticCommitStore for InMemoryOptimisticStore<()> {
    fn store_contains(&mut self, object: &unverified_rt::ObjId) -> bool {
        crate::framework::store::OptimisticCommitStore::store_contains(
            self,
            &ObjId { id: object.id },
        )
    }

    fn store_write(
        &mut self,
        task_id: unverified_rt::TaskID,
        object: &unverified_rt::ObjId,
        value: (),
    ) {
        crate::framework::store::OptimisticCommitStore::store_write(
            self,
            task_id,
            &ObjId { id: object.id },
            value,
        )
    }

    fn store_clear(&mut self) {
        crate::framework::store::OptimisticCommitStore::store_clear(self)
    }

    fn store_merge(&mut self, epoch_local_committed: &mut Self) {
        crate::framework::store::OptimisticCommitStore::store_merge(self, epoch_local_committed)
    }
}

pub fn run_round_unverified_optimistic(
    objects: usize,
    workers: usize,
    spin_iters: u64,
    lat_stride: u64,
    epoch_size: usize,
    requests: &[Vec<(u64, u64)>],
    arrivals_ns: &[u64],
) -> RoundStats {
    use unverified_rt::optimistic::{OptimisticRuntime, ReadView};
    use unverified_rt::ObjId;

    let rt = tokio::runtime::Builder::new_current_thread()
        .build()
        .unwrap();
    let mut runtime = OptimisticRuntime::new(
        InMemoryOptimisticStore::with_capacity(objects),
        workers.try_into().unwrap(),
    );
    run_epochs(
        lat_stride,
        epoch_size,
        requests,
        arrivals_ns,
        |requests| {
            requests
                .iter()
                .cloned()
                .map(|request| {
                    move |view: &mut ReadView<'_, InMemoryOptimisticStore<()>>| {
                        let writes = execute(&request, spin_iters, ObjId::new, |object| {
                            view.get(*object);
                        });
                        ((), writes)
                    }
                })
                .collect::<Vec<_>>()
        },
        |tasks| {
            rt.block_on(runtime.run_epoch(tasks))
                .expect("unverified optimistic epoch failed");
        },
    )
}

/// Aptos Block-STM over the same blocks; reads wait on unresolved earlier writers.
pub fn run_round_block_stm(
    objects: usize,
    workers: usize,
    spin_iters: u64,
    lat_stride: u64,
    block_size: usize,
    requests: &[Vec<(u64, u64)>],
    arrivals_ns: &[u64],
) -> RoundStats {
    use std::convert::Infallible;
    use unverified_rt::block_stm::{
        executor_fn, AttemptResult, BlockStmReadView, BlockStmRuntime, ReadError,
    };
    use unverified_rt::ObjId;

    type Store = InMemoryOptimisticStore<()>;
    let mut runtime = BlockStmRuntime::new(
        Store::with_capacity(objects),
        workers.try_into().unwrap(),
        || {
            executor_fn(
                move |request: &Vec<(u64, u64)>,
                      view: &mut BlockStmReadView<'_, Store>|
                      -> AttemptResult<(), (), Infallible> {
                    // A dependency halt must stop the attempt before its work.
                    let writes = request
                        .iter()
                        .map(|(id, _)| {
                            let object = ObjId::new(*id);
                            view.get(object)?;
                            Ok((object, ()))
                        })
                        .collect::<Result<_, ReadError>>()?;
                    calibrated_work(spin_iters);
                    Ok(((), writes))
                },
            )
        },
    );
    run_epochs(
        lat_stride,
        block_size,
        requests,
        arrivals_ns,
        |requests| (0..).zip(requests.iter().cloned()).collect(),
        |tasks| {
            runtime.run_block(tasks).expect("Block-STM block failed");
        },
    )
}
