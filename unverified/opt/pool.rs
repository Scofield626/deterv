use std::num::NonZeroUsize;
use std::panic::{catch_unwind, AssertUnwindSafe};

use tokio::sync::mpsc::UnboundedSender;

use super::super::worker_pool::WorkerPool as SharedPool;
use super::super::WorkerError;

pub(super) struct WorkerPool {
    inner: SharedPool,
}

// One running and one queued job per worker, so a worker that finishes a job
// does not wait for the validator to submit the next one.
const JOBS_PER_WORKER: usize = 2;

impl WorkerPool {
    pub(super) fn new(workers: NonZeroUsize) -> Self {
        Self {
            inner: SharedPool::new(workers.get(), Some(JOBS_PER_WORKER * workers.get())),
        }
    }

    /// The most jobs the caller may have outstanding.
    pub(super) fn capacity(&self) -> usize {
        JOBS_PER_WORKER * self.inner.len()
    }

    pub(super) fn submit<T: Send + 'static>(
        &self,
        index: usize,
        complete: &UnboundedSender<(usize, Result<T, WorkerError>)>,
        task: impl FnOnce() -> T + Send + 'static,
    ) {
        let complete = complete.clone();
        // At most `capacity()` jobs are outstanding, so the bounded queue has room.
        self.inner.execute(move || {
            let result = catch_unwind(AssertUnwindSafe(task)).map_err(WorkerError::from_panic);
            let _ = complete.send((index, result));
        });
    }
}

impl Drop for WorkerPool {
    fn drop(&mut self) {
        self.inner.shutdown();
    }
}
