use std::any::Any;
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

impl std::fmt::Debug for WorkerError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_tuple("WorkerError")
            .field(&format_args!("{self}"))
            .finish()
    }
}

impl std::fmt::Display for WorkerError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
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

impl std::error::Error for WorkerError {}

pub(super) struct WorkerPool {
    inner: SharedPool,
}

impl WorkerPool {
    pub(super) fn new(workers: NonZeroUsize) -> Self {
        Self {
            inner: SharedPool::new(workers.get(), Some(workers.get())),
        }
    }

    pub(super) fn len(&self) -> usize {
        self.inner.len()
    }

    pub(super) fn submit<T: Send + 'static>(
        &self,
        index: usize,
        complete: &UnboundedSender<(usize, Result<T, WorkerError>)>,
        task: impl FnOnce() -> T + Send + 'static,
    ) {
        let complete = complete.clone();
        // At most `len()` jobs are outstanding, so the bounded queue has room.
        self.inner.execute(move || {
            let result = catch_unwind(AssertUnwindSafe(task)).map_err(|panic| WorkerError {
                panic: Mutex::new(panic),
            });
            let _ = complete.send((index, result));
        });
    }
}

impl Drop for WorkerPool {
    fn drop(&mut self) {
        self.inner.shutdown();
    }
}
