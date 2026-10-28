//! Fixed worker threads and one shared queue, with a local executor per worker.
//!
//! Jobs run directly on a worker. Async adapters can spawn local futures there;
//! those futures stay on that worker and drain after the input queue closes.
#![cfg_attr(verus_keep_ghost, verus::trusted)]
use std::panic::{catch_unwind, AssertUnwindSafe};
use std::sync::Arc;
use std::thread::{self, JoinHandle};

type Job = Box<dyn FnOnce() + Send + 'static>;

pub(crate) struct WorkerPool {
    sender: Option<crossbeam_channel::Sender<Job>>,
    workers: Vec<JoinHandle<()>>,
    work_available: Arc<tokio::sync::Notify>,
}

impl WorkerPool {
    /// Use a bounded queue when the caller limits outstanding jobs.
    /// Dependency runtimes use an unbounded queue to admit successor tasks.
    pub(crate) fn new(workers: usize, queue_capacity: Option<usize>) -> Self {
        assert!(workers > 0, "worker count must be positive");
        let (sender, receiver) = match queue_capacity {
            Some(capacity) => crossbeam_channel::bounded::<Job>(capacity),
            None => crossbeam_channel::unbounded::<Job>(),
        };
        let mut pool = Self {
            sender: Some(sender),
            workers: Vec::with_capacity(workers),
            work_available: Arc::new(tokio::sync::Notify::new()),
        };
        for index in 0..workers {
            let receiver = receiver.clone();
            let work_available = pool.work_available.clone();
            let worker = thread::Builder::new()
                .name(format!("deterv-worker-{index}"))
                .spawn(move || {
                    let runtime = tokio::runtime::Builder::new_current_thread()
                        .build()
                        .expect("could not create worker executor");
                    let local = tokio::task::LocalSet::new();
                    local.spawn_local(async move {
                        while let Some(job) = next_job(&receiver, &work_available).await {
                            // A cancelled caller may leave a panicking output
                            // destructor for this worker to run.
                            let _ = catch_unwind(AssertUnwindSafe(job));
                            // Run ready local futures before taking another job.
                            tokio::task::yield_now().await;
                        }
                    });
                    runtime.block_on(local);
                })
                .expect("could not start worker thread");
            pool.workers.push(worker);
        }
        pool
    }

    pub(crate) fn len(&self) -> usize {
        self.workers.len()
    }

    /// Queue one job without blocking. Bounded callers must leave queue capacity.
    pub(crate) fn execute(&self, job: impl FnOnce() + Send + 'static) {
        self.sender
            .as_ref()
            .expect("pool is shut down")
            .try_send(Box::new(job))
            .expect("pool is shut down or its queue is full");
        self.work_available.notify_one();
    }

    /// Close the queue, drain jobs and local futures, then join the workers.
    /// A future waiting for an event that never arrives can prevent shutdown.
    pub(crate) fn shutdown(&mut self) {
        self.close();
        for worker in self.workers.drain(..) {
            let _ = worker.join();
        }
    }

    fn close(&mut self) {
        drop(self.sender.take());
        self.work_available.notify_waiters();
    }
}

/// Wait for a job; `None` once the queue is closed and drained.
async fn next_job(
    receiver: &crossbeam_channel::Receiver<Job>,
    work_available: &tokio::sync::Notify,
) -> Option<Job> {
    loop {
        // Register before checking the queue to avoid lost wakeups. Returning drops
        // the registration, which passes a wakeup it caught to another worker.
        let notified = work_available.notified();
        tokio::pin!(notified);
        notified.as_mut().enable();
        match receiver.try_recv() {
            Ok(job) => return Some(job),
            Err(crossbeam_channel::TryRecvError::Empty) => notified.await,
            Err(crossbeam_channel::TryRecvError::Disconnected) => return None,
        }
    }
}

impl Drop for WorkerPool {
    fn drop(&mut self) {
        // Preserve detached-task behavior. Owners that need to join call shutdown.
        self.close();
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::sync::mpsc;

    #[test]
    fn local_future_runs_before_next_job() {
        let mut pool = WorkerPool::new(1, None);
        let (open, gate) = mpsc::channel();
        let (log, order) = mpsc::channel();
        // Queue both jobs while the only worker is blocked.
        pool.execute(move || gate.recv().unwrap());
        let spawned = log.clone();
        pool.execute(move || {
            tokio::task::spawn_local(async move { spawned.send("local future").unwrap() });
        });
        pool.execute(move || log.send("next job").unwrap());
        open.send(()).unwrap();
        let order: Vec<_> = order.iter().take(2).collect();
        assert_eq!(order, ["local future", "next job"]);
        pool.shutdown();
    }

    #[test]
    fn blocking_jobs_wake_idle_workers() {
        // Each job blocks until all run, so a wakeup held by a busy worker strands one.
        const WORKERS: usize = 8;
        for _ in 0..200 {
            let mut pool = WorkerPool::new(WORKERS, None);
            let gate = Arc::new(std::sync::Barrier::new(WORKERS));
            let (done, finished) = mpsc::channel();
            for _ in 0..WORKERS {
                let (gate, done) = (gate.clone(), done.clone());
                pool.execute(move || {
                    gate.wait();
                    done.send(()).unwrap();
                });
            }
            for _ in 0..WORKERS {
                finished
                    .recv_timeout(std::time::Duration::from_secs(5))
                    .expect("a queued job was stranded");
            }
            pool.shutdown();
        }
    }
}
