//! Unverified optimistic epochs with tracked reads and ordered commits.
//!
//! Callbacks must be deterministic functions of tracked reads and immutable
//! parameters, without external effects or store aliases. Values must remain
//! stable through shared references. Storage must return current values, report which
//! objects it holds, and apply writes in order. No external code may change the store
//! during an unfinished epoch, including after cancellation. These are caller
//! assumptions, not proofs.
use std::error::Error;
use std::fmt::{Display, Formatter, Result as FmtResult};
use std::num::NonZeroUsize;
use std::panic::{catch_unwind, AssertUnwindSafe};
use std::sync::Arc;

use tokio::sync::mpsc;

use super::{ObjId, OptimisticCommitStore, TaskID};

mod pool;
pub use super::WorkerError;
use pool::WorkerPool;

/// Read-only task access. Even an absent object becomes a read dependency.
/// Buffered writes do not change reads within the same speculative transaction.
pub struct ReadView<'a, S: OptimisticCommitStore> {
    store: &'a S,
    // A retry reads objects that this epoch committed from the epoch-local committed store.
    epoch_local_committed: Option<&'a S>,
    reads: Vec<ObjId>,
}

impl<S: OptimisticCommitStore> ReadView<'_, S> {
    pub fn get(&mut self, object: ObjId) -> Option<S::Value> {
        let value = self
            .epoch_local_committed
            .and_then(|epoch_local_committed| epoch_local_committed.store_read(&object))
            .or_else(|| self.store.store_read(&object));
        self.reads.push(object);
        value
    }
}

struct SpeculativeTxn<V, R> {
    reads: Vec<ObjId>,
    result: R,
    writes: Vec<(ObjId, V)>,
}

fn execute<S: OptimisticCommitStore, R, F>(
    store: &S,
    epoch_local_committed: Option<&S>,
    task: F,
) -> (F, SpeculativeTxn<S::Value, R>)
where
    F: Fn(&mut ReadView<'_, S>) -> (R, Vec<(ObjId, S::Value)>),
{
    let mut view = ReadView {
        store,
        epoch_local_committed,
        // Each get records a dependency as the task runs, including missing objects.
        reads: Vec::new(),
    };
    let (result, writes) = task(&mut view);
    let txn = SpeculativeTxn {
        reads: view.reads,
        result,
        writes,
    };
    (task, txn)
}

/// Each job drops its store reference before reporting completion,
/// so the validator owns the store once every outstanding job has reported.
fn exclusive<S>(store: &mut Arc<S>) -> &mut S {
    Arc::get_mut(store).expect("a finished job still shares the store")
}

/// Accepted results in input order, with the number of discarded speculative transactions.
#[derive(Debug)]
pub struct EpochOutput<R> {
    pub results: Vec<R>,
    pub retries: usize,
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
/// Speculation reads the store, which stays unchanged during an epoch.
/// Commits go to an epoch-local committed store, which moves into the store when the epoch ends.
/// A fixed worker pool and its task queue persist across epochs.
/// Dropping the runtime waits for submitted work and joins its workers.
pub struct OptimisticRuntime<S: OptimisticCommitStore> {
    store: Arc<S>,
    // Empty between epochs, because every finished epoch merges it into the store.
    epoch_local_committed: S,
    workers: WorkerPool,
    usable: bool,
}

impl<S: OptimisticCommitStore + Default + 'static> OptimisticRuntime<S>
where
    S::Value: 'static,
{
    /// Take ownership of the store and start exactly `workers` OS threads.
    /// `S::default()` provides the empty epoch-local committed store.
    /// It must share no state with `store`.
    ///
    /// Panics if an OS thread cannot be started.
    pub fn new(store: S, workers: NonZeroUsize) -> Self {
        Self {
            store: Arc::new(store),
            epoch_local_committed: S::default(),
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
    /// The validator checks and commits each transaction once every earlier one
    /// has committed, while later transactions still speculate. It retries a transaction
    /// when an earlier commit in this epoch wrote an object that the transaction read.
    /// A retry runs on the calling thread and reads this epoch's commits. It blocks that
    /// thread's executor, so callbacks must not wait for other tasks.
    ///
    /// Speculative worker failures drain submitted jobs before returning, without
    /// committing, even after a retry failure. Otherwise, a retry failure preserves
    /// earlier commits. Cancellation leaves the runtime unusable and store values
    /// unchanged. Storage panics have no rollback and, like cancellation, can leave
    /// submitted jobs to finish in the background. Dropping the runtime waits for
    /// them, so callbacks must finish without requiring the dropping thread.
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
        let mut epoch = EpochOutput {
            results: Vec::with_capacity(tasks.len()),
            retries: 0,
        };
        let mut pending = tasks.into_iter().enumerate();
        let (complete, mut completed) = mpsc::unbounded_channel();
        let mut active = 0;
        let mut failure = None;
        // Every speculation runs unless one fails, so a later speculative failure
        // still overrides a retry failure.
        let mut discarded = false;
        // Each step refills the queue, then records one finished speculation or commits one
        // transaction, so workers keep speculating while the validator retries.
        loop {
            while !discarded && active < self.workers.capacity() {
                let Some((index, task)) = pending.next() else {
                    break;
                };
                let store = Arc::clone(&self.store);
                self.workers
                    .submit(index, &complete, move || execute(&*store, None, task));
                active += 1;
            }
            let index = epoch.results.len();
            let ready = failure.is_none() && txns.get(index).is_some_and(Option::is_some);
            // Wait for a speculation only when no transaction is ready to commit.
            let finished = match completed.try_recv() {
                Ok(finished) => Some(finished),
                Err(_) if !ready && active > 0 => completed.recv().await,
                Err(_) => None,
            };
            if let Some((finished, result)) = finished {
                active -= 1;
                match result {
                    Ok(txn) => txns[finished] = Some(txn),
                    Err(source) => {
                        if !discarded {
                            // Discard the accepted prefix so that the store stays unchanged.
                            discarded = true;
                            self.epoch_local_committed.store_clear();
                            failure = Some(EpochError::Worker {
                                task: finished,
                                committed: 0,
                                source,
                            });
                        }
                    }
                }
                continue;
            }
            if !ready {
                break;
            }
            let (task, mut txn) = txns[index].take().unwrap();
            // A read is stale exactly when an earlier commit in this epoch wrote its object.
            let stale = txn
                .reads
                .iter()
                .any(|object| self.epoch_local_committed.store_contains(object));
            if stale {
                // Drop the stale output before retrying, including its writes.
                drop(txn);
                let (store, epoch_local_committed) = (&*self.store, &self.epoch_local_committed);
                match catch_unwind(AssertUnwindSafe(|| {
                    execute(store, Some(epoch_local_committed), task)
                })) {
                    Ok((_, replacement)) => txn = replacement,
                    Err(panic) => {
                        failure = Some(EpochError::Worker {
                            task: index,
                            committed: index,
                            source: WorkerError::from_panic(panic),
                        });
                        continue;
                    }
                }
                epoch.retries += 1;
            }
            // Writes keep their callback order, so the last write to an object wins.
            for (object, value) in txn.writes {
                self.epoch_local_committed
                    .store_write(index as TaskID, &object, value);
            }
            epoch.results.push(txn.result);
        }
        // Every job has reported, so no worker reads the store.
        exclusive(&mut self.store).store_merge(&mut self.epoch_local_committed);
        if let Some(error) = failure {
            return Err(error);
        }
        self.usable = true;
        Ok(epoch)
    }
}
