use std::any::Any;
use std::error::Error;
use std::fmt::{Debug, Display, Formatter, Result as FmtResult};
use std::num::NonZeroUsize;
use std::panic::{catch_unwind, AssertUnwindSafe};
use std::sync::Mutex;

use tokio::sync::mpsc::UnboundedSender;

use super::super::worker_pool::WorkerPool as SharedPool;

/// A callback panicked on a runtime-owned worker.
pub struct WorkerError {
    // Preserve the panic payload and keep errors shareable across threads.
    panic: Mutex<Box<dyn Any + Send>>,
}

impl WorkerError {
    pub(crate) fn from_panic(panic: Box<dyn Any + Send>) -> Self {
        Self {
            panic: Mutex::new(panic),
        }
    }
}

impl Debug for WorkerError {
    fn fmt(&self, f: &mut Formatter<'_>) -> FmtResult {
        f.debug_tuple("WorkerError")
            .field(&format_args!("{self}"))
            .finish()
    }
}

impl Display for WorkerError {
    fn fmt(&self, f: &mut Formatter<'_>) -> FmtResult {
        let panic = self.panic.lock().unwrap_or_else(|error| error.into_inner());
        let message = if let Some(message) = panic.downcast_ref::<String>() {
            message.as_str()
        } else if let Some(message) = panic.downcast_ref::<&str>() {
            message
        } else {
            "non-string panic payload"
        };
        write!(f, "worker panicked: {message}")
    }
}

impl Error for WorkerError {}

pub(super) struct WorkerPool {
    inner: SharedPool,
}

// One running and one queued job per worker, so a worker that finishes a job
// does not wait for the coordinator to submit the next one.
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
