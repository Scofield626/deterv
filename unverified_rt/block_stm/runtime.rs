use std::collections::HashSet;
use std::num::NonZeroUsize;
use std::panic::{catch_unwind, AssertUnwindSafe};
use std::sync::atomic::Ordering;
use std::sync::{mpsc, Arc, Barrier};
use std::time::{Duration, Instant};

use super::super::{optimistic::WorkerError, worker_pool::WorkerPool};
use super::aptos::scheduler::Scheduler;
use super::data::BlockStmData;
use super::worker::{run_worker, BlockStmCounters};
use super::{BlockError, BlockStmExecutor, BlockStmStats, CommitStore, TaskID};

#[derive(Debug)]
pub struct BlockStmOutput<O> {
    pub results: Vec<O>,
    pub stats: BlockStmStats,
    /// Elapsed time for the final store-write phase, excluding speculative execution and validation.
    pub store_apply_time: Duration,
}

/// Owns storage and persistent workers/executors; permits one block at a time.
/// Executors move to a worker for each block and retain their caches across blocks.
/// A failed or panicked block makes this runtime unusable. Dropping it joins workers.
pub struct BlockStmRuntime<S: CommitStore, E> {
    store: Arc<S>,
    pool: WorkerPool,
    // Frees each successful block's version map and read sets off the caller's path, like Aptos's DEFAULT_DROPPER.
    // One thread suffices because blocks run one at a time.
    dropper: WorkerPool,
    executors: Vec<E>,
    usable: bool,
}

impl<S: CommitStore, E> BlockStmRuntime<S, E> {
    /// Create one executor per worker and warm all pool threads before returning.
    /// The factory runs on the calling thread; executors later move to workers.
    pub fn new(store: S, workers: NonZeroUsize, mut factory: impl FnMut() -> E) -> Self {
        let executors = (0..workers.get()).map(|_| factory()).collect();
        let pool = WorkerPool::new(workers.get(), Some(workers.get()));
        let gate = Arc::new(Barrier::new(workers.get()));
        let (ready, initialized) = mpsc::channel();
        for _ in 0..workers.get() {
            let gate = gate.clone();
            let ready = ready.clone();
            pool.execute(move || {
                gate.wait();
                let _ = ready.send(());
            });
        }
        for _ in 0..workers.get() {
            initialized.recv().expect("worker initialization failed");
        }
        Self {
            store: Arc::new(store),
            pool,
            dropper: WorkerPool::new(1, None),
            executors,
            usable: true,
        }
    }

    /// Inspect storage or reset it between successful blocks. Do not keep writer aliases.
    pub fn store(&self) -> &S {
        &self.store
    }
}

impl<S, E> BlockStmRuntime<S, E>
where
    S: CommitStore + 'static,
    S::Value: Clone + PartialEq + Sync + 'static,
    E: BlockStmExecutor<S> + Send + 'static,
    E::Transaction: Send + Sync + 'static,
    E::Output: Send + 'static,
    E::Error: Send + 'static,
{
    /// Execute and validate speculatively, then apply accepted batches in input order.
    /// Reads require a stable store without external writers. Bodies must return and
    /// use only the read view and returned writes for shared-state access.
    /// Errors before application leave storage unchanged. A store-application panic
    /// can leave partial effects; there is no rollback or automatic sequential fallback.
    pub fn run_block(
        &mut self,
        tasks: Vec<(TaskID, E::Transaction)>,
    ) -> Result<BlockStmOutput<E::Output>, BlockError<E::Error>> {
        self.check_block_inputs(&tasks)?;
        if tasks.is_empty() {
            return Ok(BlockStmOutput {
                results: Vec::new(),
                stats: BlockStmStats::default(),
                store_apply_time: Duration::ZERO,
            });
        }

        // Restore reuse only after both worker execution and store application succeed.
        self.usable = false;
        let data = Arc::new(BlockStmData::new(tasks.len()));
        let tasks = Arc::new(tasks);
        let stats = self.execute_workers(&tasks, &data)?;
        let data = Arc::try_unwrap(data)
            .ok()
            .expect("workers must release block data");
        let output = self.apply_outputs(&tasks, data, stats);
        self.usable = true;
        Ok(output)
    }

    fn check_block_inputs(
        &self,
        tasks: &[(TaskID, E::Transaction)],
    ) -> Result<(), BlockError<E::Error>> {
        if !self.usable {
            return Err(BlockError::Unusable);
        }
        let mut ids = HashSet::new();
        for (id, _) in tasks {
            if !ids.insert(*id) {
                return Err(BlockError::DuplicateTaskId(*id));
            }
        }
        if tasks.len() >= u32::MAX as usize {
            return Err(BlockError::TooManyTransactions);
        }
        Ok(())
    }

    // Dispatch one job per executor, then recover every executor before returning any failure.
    fn execute_workers(
        &mut self,
        tasks: &Arc<Vec<(TaskID, E::Transaction)>>,
        data: &Arc<BlockStmData<S::Value, E::Output>>,
    ) -> Result<BlockStmStats, BlockError<E::Error>> {
        // Aptos's executor.rs::execute_transactions_parallel also creates a scheduler for each non-empty block.
        // Transaction states and validation waves belong to this block; our workers and executors persist across blocks.
        let scheduler = Arc::new(Scheduler::new(tasks.len() as u32));
        let counters = Arc::new(BlockStmCounters::default());
        let (finished, completed) = mpsc::channel();
        let count = self.executors.len();
        let incarnation_limit = count
            .saturating_pow(2)
            .saturating_add(tasks.len())
            .saturating_add(30);
        for mut executor in self.executors.drain(..) {
            // Pool jobs require owned 'static handles; Arc clones share data without copying its contents.
            let scheduler = scheduler.clone();
            let data = data.clone();
            let counters = counters.clone();
            let tasks = tasks.clone();
            let store = self.store.clone();
            let finished = finished.clone();
            self.pool.execute(move || {
                let result = catch_unwind(AssertUnwindSafe(|| {
                    run_worker(
                        &mut executor,
                        store.as_ref(),
                        &tasks,
                        &scheduler,
                        &data,
                        &counters,
                        incarnation_limit,
                    )
                }))
                .unwrap_or_else(|panic| Err(BlockError::Worker(WorkerError::from_panic(panic))));
                if result.is_err() {
                    scheduler.halt();
                }
                // Release handles before sending: the caller can immediately try_unwrap(data) after receiving completion.
                drop((data, scheduler, counters, tasks, store));
                let _ = finished.send((executor, result));
            });
        }
        drop(finished);

        // Keep receiving after an error so no worker can still access this block when we return.
        let mut failure = None;
        for _ in 0..count {
            let (executor, result) = completed.recv().expect("worker did not report completion");
            self.executors.push(executor);
            if failure.is_none() {
                failure = result.err();
            }
        }
        if let Some(error) = failure {
            return Err(error);
        }
        Ok(counters.snapshot(data.dependency_waits.load(Ordering::Relaxed)))
    }

    fn apply_outputs(
        &self,
        tasks: &[(TaskID, E::Transaction)],
        mut data: BlockStmData<S::Value, E::Output>,
        stats: BlockStmStats,
    ) -> BlockStmOutput<E::Output> {
        let outputs = data.take_outputs();
        self.dropper.execute(move || drop(data));
        let start = Instant::now();
        let mut results = Vec::with_capacity(outputs.len());
        for ((id, _), (output, writes)) in tasks.iter().zip(outputs) {
            self.store.store_apply(*id, &writes);
            results.push(output);
        }
        let store_apply_time = start.elapsed();
        BlockStmOutput {
            results,
            stats,
            store_apply_time,
        }
    }
}

impl<S: CommitStore, E> Drop for BlockStmRuntime<S, E> {
    fn drop(&mut self) {
        self.pool.shutdown();
        self.dropper.shutdown();
    }
}
