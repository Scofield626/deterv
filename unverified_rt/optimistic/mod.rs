//! Unverified optimistic epochs with tracked reads and ordered commits.
//!
//! Callbacks must be deterministic functions of tracked reads and immutable
//! parameters, without external effects or store aliases. Values must remain
//! stable through shared references. Storage must return current values and apply
//! writes in order. No external code may change the store during an unfinished
//! epoch, including after cancellation. These are caller assumptions, not proofs.
use std::collections::HashSet;
use std::error::Error;
use std::fmt::{Display, Formatter, Result as FmtResult};
use std::num::NonZeroUsize;
use std::sync::Arc;
use std::time::{Duration, Instant};

use tokio::sync::mpsc;

use super::{CommitStore, ObjId};

mod pool;
mod timing;
pub use pool::WorkerError;
use pool::WorkerPool;
pub use timing::EpochTimings;

/// Read-only task access. Even an absent object becomes a read dependency.
/// Buffered writes do not change reads within the same speculative transaction.
pub struct ReadView<'a, S: CommitStore> {
    store: &'a S,
    reads: HashSet<ObjId>,
}

impl<S: CommitStore> ReadView<'_, S> {
    pub fn get(&mut self, object: ObjId) -> Option<S::Value> {
        self.reads.insert(object);
        self.store.store_read(&object)
    }
}

struct SpeculativeTxn<V, R> {
    reads: HashSet<ObjId>,
    result: R,
    execution: Duration,
    writes: Vec<(ObjId, V)>,
}

fn execute<S: CommitStore, R, F>(store: Arc<S>, task: F) -> (F, SpeculativeTxn<S::Value, R>)
where
    F: Fn(&mut ReadView<'_, S>) -> (R, Vec<(ObjId, S::Value)>),
{
    let mut view = ReadView {
        store: store.as_ref(),
        // Each get records a dependency as the task runs, including missing objects.
        reads: HashSet::new(),
    };
    let start = Instant::now();
    let (result, writes) = task(&mut view);
    let execution = start.elapsed();
    let txn = SpeculativeTxn {
        reads: view.reads,
        result,
        execution,
        writes,
    };
    (task, txn)
}

/// Accepted results in input order, with the number of discarded speculative transactions.
#[derive(Debug)]
pub struct EpochOutput<R> {
    pub results: Vec<R>,
    pub retries: usize,
    pub timings: EpochTimings,
}

#[derive(Debug)]
pub enum EpochError {
    /// A previous epoch failed, panicked, or was cancelled.
    Unusable,
    /// `task` is the zero-based input position; `committed` is the accepted prefix.
    Worker {
        task: usize,
        committed: usize,
        source: WorkerError,
    },
}

impl Display for EpochError {
    fn fmt(&self, f: &mut Formatter<'_>) -> FmtResult {
        match self {
            Self::Unusable => write!(f, "runtime is unusable after an incomplete epoch"),
            Self::Worker {
                task,
                committed,
                source,
            } => {
                write!(f, "task {task} failed after {committed} commits: {source}")
            }
        }
    }
}

impl Error for EpochError {
    fn source(&self) -> Option<&(dyn Error + 'static)> {
        match self {
            Self::Unusable => None,
            Self::Worker { source, .. } => Some(source),
        }
    }
}

/// Owns the shared store and allows only one epoch at a time.
/// A fixed worker pool and its task queue persist across epochs.
/// Dropping the runtime waits for submitted work and joins its workers.
pub struct OptimisticRuntime<S: CommitStore> {
    store: Arc<S>,
    workers: WorkerPool,
    usable: bool,
}

impl<S: CommitStore + 'static> OptimisticRuntime<S>
where
    S::Value: 'static,
{
    /// Take ownership of the store and start exactly `workers` OS threads.
    ///
    /// Panics if an OS thread cannot be started.
    pub fn new(store: S, workers: NonZeroUsize) -> Self {
        Self {
            store: Arc::new(store),
            workers: WorkerPool::new(workers),
            usable: true,
        }
    }

    /// Inspect committed values, including a partial prefix after failure.
    /// Do not modify storage while an epoch remains unfinished.
    pub fn store(&self) -> &S {
        &self.store
    }

    /// Execute a fixed batch. Each callback runs once, or twice after a conflict.
    /// Callbacks must also handle epoch-start values, including missing objects.
    /// Storage receives the zero-based input position as the task ID for each epoch.
    ///
    /// Speculative worker failures drain submitted jobs before returning, without
    /// committing. A retry failure preserves earlier commits. There is no rollback
    /// for panics during write application. Cancellation leaves the runtime unusable;
    /// submitted jobs can finish in the background. Dropping the runtime waits
    /// for them, so callbacks must finish without requiring the dropping thread.
    pub async fn run_epoch<F, R>(&mut self, tasks: Vec<F>) -> Result<EpochOutput<R>, EpochError>
    where
        F: Fn(&mut ReadView<'_, S>) -> (R, Vec<(ObjId, S::Value)>) + Send + 'static,
        R: Send + 'static,
    {
        if !self.usable {
            return Err(EpochError::Unusable);
        }
        // Set this before any user code or await; unwinding must not allow reuse.
        self.usable = false;
        let mut txns: Vec<_> = (0..tasks.len()).map(|_| None).collect();
        let mut pending = tasks.into_iter().enumerate();
        let (complete, mut completed) = mpsc::unbounded_channel();
        let mut active = 0;
        let mut failure = None;
        let mut timings = EpochTimings::default();
        loop {
            while failure.is_none() && active < self.workers.len() {
                let Some((index, task)) = pending.next() else {
                    break;
                };
                let store = Arc::clone(&self.store);
                self.workers
                    .submit(index, &complete, move || execute(store, task));
                active += 1;
            }
            if active == 0 {
                break;
            }
            let start = Instant::now();
            let (index, result) = completed.recv().await.unwrap();
            timings.barrier_wait += start.elapsed();
            active -= 1;
            match result {
                Ok(txn) => {
                    timings.execution += txn.1.execution;
                    txns[index] = Some(txn);
                }
                Err(source) => {
                    if failure.is_none() {
                        failure = Some(EpochError::Worker {
                            task: index,
                            committed: 0,
                            source,
                        });
                    }
                }
            }
        }
        if let Some(error) = failure {
            return Err(error);
        }

        // Every speculative job has completed. Only accepted writes affect validation.
        let mut changed = HashSet::new();
        let mut epoch = EpochOutput {
            results: Vec::with_capacity(txns.len()),
            retries: 0,
            timings,
        };
        for (index, txn) in txns.into_iter().enumerate() {
            let (task, mut txn) = txn.unwrap();
            let start = Instant::now();
            let stale = !txn.reads.is_disjoint(&changed);
            epoch.timings.validation += start.elapsed();
            if stale {
                // Drop the stale output before retrying, including its writes.
                drop(txn);
                let store = Arc::clone(&self.store);
                let start = Instant::now();
                self.workers
                    .submit(index, &complete, move || execute(store, task));
                let (_, result) = completed.recv().await.unwrap();
                let (_, replacement) = result.map_err(|source| EpochError::Worker {
                    task: index,
                    committed: index,
                    source,
                })?;
                epoch.timings.retry += start.elapsed();
                epoch.timings.execution += replacement.execution;
                txn = replacement;
                epoch.retries += 1;
            }
            let start = Instant::now();
            self.store.store_apply(index as u64, &txn.writes);
            for (object, _) in &txn.writes {
                changed.insert(*object);
            }
            epoch.results.push(txn.result);
            epoch.timings.commit += start.elapsed();
        }
        self.usable = true;
        Ok(epoch)
    }
}
