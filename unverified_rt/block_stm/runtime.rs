use std::collections::HashSet;
use std::num::NonZeroUsize;
use std::panic::{catch_unwind, AssertUnwindSafe};
use std::sync::{mpsc, Arc, Barrier, Condvar, Mutex};
use std::time::{Duration, Instant};

use super::super::{optimistic::WorkerError, worker_pool::WorkerPool};
use super::state::BlockStmState;
use super::{
    BlockError, BlockStmExecutor, BlockStmReadView, BlockStmStats, CommitStore, ReadError, TaskID,
};

type SharedState<V, O> = (Mutex<BlockStmState<V, O>>, Condvar);

#[derive(Debug)]
pub struct BlockOutput<O> {
    pub results: Vec<O>,
    pub stats: BlockStmStats,
    pub application_time: Duration,
}

/// Owns storage and persistent workers/executors; permits one block at a time.
/// Executors move to a worker for each block and retain their caches across blocks.
/// A failed or panicked block makes this runtime unusable. Dropping it joins workers.
pub struct BlockStmRuntime<S: CommitStore, E> {
    store: Arc<S>,
    pool: WorkerPool,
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
    S::Value: Clone + 'static,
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
    ) -> Result<BlockOutput<E::Output>, BlockError<E::Error>> {
        if !self.usable {
            return Err(BlockError::Unusable);
        }
        let mut ids = HashSet::new();
        for (id, _) in &tasks {
            if !ids.insert(*id) {
                return Err(BlockError::DuplicateTaskId(*id));
            }
        }
        self.usable = false;
        let shared = Arc::new((Mutex::new(BlockStmState::new(tasks.len())), Condvar::new()));
        let tasks = Arc::new(tasks);
        let (finished, completed) = mpsc::channel();
        let count = self.executors.len();
        for mut executor in self.executors.drain(..) {
            let shared = shared.clone();
            let tasks = tasks.clone();
            let store = self.store.clone();
            let finished = finished.clone();
            self.pool.execute(move || {
                let result = catch_unwind(AssertUnwindSafe(|| {
                    run_worker(&mut executor, store.as_ref(), &tasks, &shared)
                }))
                .unwrap_or_else(|panic| Err(BlockError::Worker(WorkerError::from_panic(panic))));
                if result.is_err() {
                    shared.0.lock().unwrap_or_else(|e| e.into_inner()).stopped = true;
                    shared.1.notify_all();
                }
                // Release block references before reporting completion to the caller.
                drop(shared);
                drop(tasks);
                drop(store);
                let _ = finished.send((executor, result));
            });
        }
        drop(finished);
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
        let (mutex, _) = Arc::try_unwrap(shared)
            .ok()
            .expect("workers must release block state");
        let state = mutex.into_inner().unwrap();
        let stats = state.stats;
        let outputs = state.into_accepted_outputs();
        let start = Instant::now();
        let mut results = Vec::with_capacity(outputs.len());
        for ((id, _), (output, writes)) in tasks.iter().zip(outputs) {
            self.store.store_apply(*id, &writes);
            results.push(output);
        }
        let application_time = start.elapsed();
        self.usable = true;
        Ok(BlockOutput {
            results,
            stats,
            application_time,
        })
    }
}

fn run_worker<S, E>(
    executor: &mut E,
    store: &S,
    tasks: &[(TaskID, E::Transaction)],
    shared: &SharedState<S::Value, E::Output>,
) -> Result<(), BlockError<E::Error>>
where
    S: CommitStore,
    S::Value: Clone,
    E: BlockStmExecutor<S>,
{
    loop {
        let (index, incarnation) = {
            let mut state = shared.0.lock().unwrap();
            loop {
                if state.stopped {
                    return Ok(());
                }
                if let Some(execution) = state.next_execution() {
                    break execution;
                }
                if state.all_accepted() {
                    shared.1.notify_all();
                    return Ok(());
                }
                state = shared.1.wait(state).unwrap();
            }
        };
        let mut reads = Vec::new();
        let mut dependency = None;
        let mut read = |object| match shared.0.lock().unwrap().read(object, index) {
            Ok((version, value)) => {
                reads.push((object, version));
                Ok(if version.is_none() {
                    store.store_read(&object)
                } else {
                    value
                })
            }
            Err(writer) => {
                dependency = Some(writer);
                Err(ReadError { _private: () })
            }
        };
        let (task_id, transaction) = &tasks[index];
        let result = executor.execute(transaction, &mut BlockStmReadView { read: &mut read });
        let mut state = shared.0.lock().unwrap();
        if state.stopped {
            return Ok(());
        }
        if let Some(writer) = dependency {
            // Even a callback that catches the read error cannot publish this attempt.
            state.suspend(index, incarnation, writer);
        } else {
            match result {
                Ok((output, writes)) => {
                    assert!(state.publish_attempt(index, incarnation, reads, writes, output));
                }
                Err(error) => {
                    state.stopped = true;
                    shared.1.notify_all();
                    return Err(BlockError::Execution {
                        task_id: *task_id,
                        error,
                    });
                }
            }
        }
        shared.1.notify_all();
    }
}

impl<S: CommitStore, E> Drop for BlockStmRuntime<S, E> {
    fn drop(&mut self) {
        self.pool.shutdown();
    }
}
