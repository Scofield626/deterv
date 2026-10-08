use std::any::Any;
use std::num::NonZeroUsize;
use std::panic::{catch_unwind, AssertUnwindSafe};
use std::sync::Mutex;
use std::thread::{self, JoinHandle};

use crossbeam_channel::{bounded, Sender};
use tokio::sync::mpsc::UnboundedSender;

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

type Job = Box<dyn FnOnce() + Send + 'static>;

pub(super) struct WorkerPool {
    jobs: Option<Sender<Job>>,
    threads: Vec<JoinHandle<()>>,
}

impl WorkerPool {
    pub(super) fn new(workers: NonZeroUsize) -> Self {
        let (sender, receiver) = bounded::<Job>(workers.get());
        let mut pool = Self {
            jobs: Some(sender),
            threads: Vec::with_capacity(workers.get()),
        };
        for index in 0..workers.get() {
            let receiver = receiver.clone();
            let thread = thread::Builder::new()
                .name(format!("deterv-optimistic-{index}"))
                .spawn(move || {
                    while let Ok(job) = receiver.recv() {
                        // Cancelled epochs can drop user outputs on this thread.
                        // A panicking destructor must not stop the worker loop.
                        let _ = catch_unwind(AssertUnwindSafe(job));
                    }
                })
                .expect("could not start optimistic worker");
            pool.threads.push(thread);
        }
        pool
    }

    pub(super) fn len(&self) -> usize {
        self.threads.len()
    }

    pub(super) fn submit<T: Send + 'static>(
        &self,
        index: usize,
        complete: &UnboundedSender<(usize, Result<T, WorkerError>)>,
        task: impl FnOnce() -> T + Send + 'static,
    ) {
        let complete = complete.clone();
        let job = Box::new(move || {
            let result = catch_unwind(AssertUnwindSafe(task)).map_err(|panic| WorkerError {
                panic: Mutex::new(panic),
            });
            let _ = complete.send((index, result));
        });
        // The coordinator keeps at most `len()` jobs outstanding, so this queue
        // always has capacity. Submission must not block the async coordinator.
        assert!(self.jobs.as_ref().unwrap().try_send(job).is_ok());
    }
}

impl Drop for WorkerPool {
    fn drop(&mut self) {
        // Disconnect the queue, drain submitted work, then join each worker once.
        drop(self.jobs.take());
        for thread in self.threads.drain(..) {
            let _ = thread.join();
        }
    }
}
