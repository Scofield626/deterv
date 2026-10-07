//! Unverified optimistic epochs with tracked reads and ordered commits.
//!
//! Callbacks must be deterministic functions of tracked reads and immutable
//! parameters, without external effects or store aliases. Values must remain
//! stable through shared references. These are caller assumptions, not proofs.
use std::collections::{HashMap, HashSet};
use std::num::NonZeroUsize;
use std::sync::Arc;

use tokio::task::{JoinError, JoinSet};

use super::ObjId;

/// Read-only task access. Even an absent object becomes a read dependency.
/// Buffered writes do not change reads within the same attempt.
pub struct ReadView<'a, V> {
    store: &'a HashMap<ObjId, V>,
    reads: HashSet<ObjId>,
}

impl<'a, V> ReadView<'a, V> {
    pub fn get(&mut self, object: ObjId) -> Option<&'a V> {
        self.reads.insert(object);
        self.store.get(&object)
    }
}

struct Attempt<V, R> {
    reads: HashSet<ObjId>,
    result: R,
    writes: Vec<(ObjId, V)>,
}

fn execute<V, R, F>(store: Arc<HashMap<ObjId, V>>, task: F) -> (F, Attempt<V, R>)
where
    F: Fn(&mut ReadView<'_, V>) -> (R, Vec<(ObjId, V)>),
{
    let mut view = ReadView {
        store: &store,
        reads: HashSet::new(),
    };
    let (result, writes) = task(&mut view);
    let attempt = Attempt {
        reads: view.reads,
        result,
        writes,
    };
    (task, attempt)
}

/// Accepted results in input order, with the number of discarded attempts.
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
        source: JoinError,
    },
}

impl std::fmt::Display for EpochError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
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

impl std::error::Error for EpochError {
    fn source(&self) -> Option<&(dyn std::error::Error + 'static)> {
        match self {
            Self::Unusable => None,
            Self::Worker { source, .. } => Some(source),
        }
    }
}

/// Owns the shared store and allows only one epoch at a time.
/// The worker limit bounds jobs, but completed attempts remain buffered.
pub struct Runtime<V> {
    store: Arc<HashMap<ObjId, V>>,
    workers: NonZeroUsize,
    usable: bool,
}

impl<V: Send + Sync + 'static> Runtime<V> {
    pub fn new(store: HashMap<ObjId, V>, workers: NonZeroUsize) -> Self {
        Self {
            store: Arc::new(store),
            workers,
            usable: true,
        }
    }

    /// Inspect committed values, including a partial prefix after failure.
    pub fn store(&self) -> &HashMap<ObjId, V> {
        &self.store
    }

    /// Execute a fixed batch. Each callback runs once, or twice after a conflict.
    /// Callbacks must also handle epoch-start values, including missing objects.
    ///
    /// Speculative worker failures drain submitted jobs before returning, without
    /// committing. A retry failure preserves earlier commits. There is no rollback
    /// for panics during write application. Cancellation leaves the runtime unusable;
    /// already running blocking jobs can finish in the background.
    pub async fn run_epoch<F, R>(&mut self, tasks: Vec<F>) -> Result<EpochOutput<R>, EpochError>
    where
        F: Fn(&mut ReadView<'_, V>) -> (R, Vec<(ObjId, V)>) + Send + 'static,
        R: Send + 'static,
    {
        if !self.usable {
            return Err(EpochError::Unusable);
        }
        // Set this before any user code or await; unwinding must not allow reuse.
        self.usable = false;
        let mut attempts: Vec<_> = (0..tasks.len()).map(|_| None).collect();
        let mut pending = tasks.into_iter().enumerate();
        let mut jobs = JoinSet::new();
        let mut positions = HashMap::new();
        let mut failure = None;
        loop {
            while failure.is_none() && jobs.len() < self.workers.get() {
                let Some((index, task)) = pending.next() else {
                    break;
                };
                let store = Arc::clone(&self.store);
                let job = jobs.spawn_blocking(move || execute(store, task));
                positions.insert(job.id(), index);
            }
            let Some(joined) = jobs.join_next_with_id().await else {
                break;
            };
            match joined {
                Ok((id, attempt)) => {
                    let index = positions.remove(&id).unwrap();
                    attempts[index] = Some(attempt);
                }
                Err(source) => {
                    let task = positions.remove(&source.id()).unwrap();
                    if failure.is_none() {
                        failure = Some(EpochError::Worker {
                            task,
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

        // Every worker has joined. Only accepted writes can affect validation.
        let mut changed = HashSet::new();
        let mut epoch = EpochOutput {
            results: Vec::with_capacity(attempts.len()),
            retries: 0,
        };
        for (index, attempt) in attempts.into_iter().enumerate() {
            let (task, mut attempt) = attempt.unwrap();
            if !attempt.reads.is_disjoint(&changed) {
                // Drop the stale output before retrying, including its writes.
                drop(attempt);
                let store = Arc::clone(&self.store);
                let (_, replacement) = tokio::task::spawn_blocking(move || execute(store, task))
                    .await
                    .map_err(|source| EpochError::Worker {
                        task: index,
                        committed: index,
                        source,
                    })?;
                attempt = replacement;
                epoch.retries += 1;
            }
            let store = Arc::get_mut(&mut self.store).unwrap();
            for (object, value) in attempt.writes {
                store.insert(object, value);
                changed.insert(object);
            }
            epoch.results.push(attempt.result);
        }
        self.usable = true;
        Ok(epoch)
    }
}
