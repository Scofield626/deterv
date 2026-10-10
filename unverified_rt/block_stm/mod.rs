//! Typed transactions, a sequential reference, and the pinned Aptos Block-STM v1 runtime.
use std::collections::{HashMap, HashSet};
use std::error::Error;
use std::fmt::{self, Display, Formatter};
use std::marker::PhantomData;

use super::{CommitStore, ObjId, TaskID};

#[cfg(feature = "aptos-block-stm")]
mod aptos;
#[cfg(feature = "aptos-block-stm")]
mod data;
#[cfg(feature = "aptos-block-stm")]
mod runtime;
#[cfg(feature = "aptos-block-stm")]
mod worker;
#[cfg(feature = "aptos-block-stm")]
pub use runtime::{BlockStmOutput, BlockStmRuntime};
#[cfg(feature = "aptos-block-stm")]
pub use worker::BlockStmStats;

/// Execution halted while a read waited for an earlier speculative writer.
/// Propagate this with `?`; it is neither an absent value nor an application failure.
#[derive(Debug)]
pub struct ReadError {
    _private: (),
}

impl Display for ReadError {
    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        f.write_str("execution halted during a dependency read")
    }
}

impl Error for ReadError {}

/// An interrupted attempt or a fatal executor failure.
#[derive(Debug)]
pub enum AttemptError<E> {
    Dependency(ReadError),
    Failed(E),
}

impl<E> From<ReadError> for AttemptError<E> {
    fn from(error: ReadError) -> Self {
        Self::Dependency(error)
    }
}

impl<E: Display> Display for AttemptError<E> {
    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        match self {
            Self::Dependency(error) => Display::fmt(error, f),
            Self::Failed(error) => Display::fmt(error, f),
        }
    }
}

impl<E: Error + 'static> Error for AttemptError<E> {
    fn source(&self) -> Option<&(dyn Error + 'static)> {
        match self {
            Self::Dependency(error) => Some(error),
            Self::Failed(error) => Some(error),
        }
    }
}

/// The output and ordered writes from one execution attempt, before acceptance.
pub type AttemptResult<V, O, E> = Result<(O, Vec<(ObjId, V)>), AttemptError<E>>;

/// Tracked reads for one Block-STM attempt.
/// Unlike `optimistic::ReadView`, this view reads live speculative versions.
/// The concurrent runtime waits inside `get` for unresolved earlier writers.
/// `Ok(None)` means absence; `Err(ReadError)` means execution halted during a wait.
/// Repeated reads of the same object reuse the captured value within an attempt.
/// The sequential runner uses an overlay and never returns a dependency error.
/// Buffered writes stay in the executor until it returns; reads do not see them.
pub struct BlockStmReadView<'a, S: CommitStore> {
    read: &'a mut dyn FnMut(ObjId) -> Result<Option<S::Value>, ReadError>,
}

impl<S: CommitStore> BlockStmReadView<'_, S> {
    pub fn get(&mut self, object: ObjId) -> Result<Option<S::Value>, ReadError> {
        (self.read)(object)
    }
}

/// Executes typed transactions using worker-local state.
///
/// Attempts must depend only on immutable input and supplied reads, with no external
/// effects or direct store access. A retry starts fresh transaction-local state.
/// Caches and other executor state must not change transaction results.
/// An application-level rejection may be an ordinary `Output`; `Failed` stops the block.
pub trait BlockStmExecutor<S: CommitStore> {
    type Transaction;
    type Output;
    type Error;

    fn execute(
        &mut self,
        transaction: &Self::Transaction,
        view: &mut BlockStmReadView<'_, S>,
    ) -> AttemptResult<S::Value, Self::Output, Self::Error>;
}

/// Adapts a repeatable callback to the typed executor interface.
pub struct FnExecutor<T, F> {
    execute: F,
    transaction: PhantomData<fn(&T)>,
}

pub fn executor_fn<T, F>(execute: F) -> FnExecutor<T, F> {
    FnExecutor {
        execute,
        transaction: PhantomData,
    }
}

impl<S, T, O, E, F> BlockStmExecutor<S> for FnExecutor<T, F>
where
    S: CommitStore,
    F: FnMut(&T, &mut BlockStmReadView<'_, S>) -> AttemptResult<S::Value, O, E>,
{
    type Transaction = T;
    type Output = O;
    type Error = E;

    fn execute(
        &mut self,
        transaction: &T,
        view: &mut BlockStmReadView<'_, S>,
    ) -> AttemptResult<S::Value, O, E> {
        (self.execute)(transaction, view)
    }
}

/// A block was rejected before applying any writes.
#[derive(Debug)]
pub enum BlockError<E> {
    DuplicateTaskId(TaskID),
    TooManyTransactions,
    Unusable,
    Worker(super::optimistic::WorkerError),
    Execution {
        task_id: TaskID,
        error: AttemptError<E>,
    },
}

impl<E: Display> Display for BlockError<E> {
    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        match self {
            Self::DuplicateTaskId(id) => write!(f, "duplicate task ID {id}"),
            Self::TooManyTransactions => {
                f.write_str("Aptos requires fewer than u32::MAX transactions")
            }
            Self::Unusable => f.write_str("runtime cannot be reused after a failed block"),
            Self::Worker(error) => Display::fmt(error, f),
            Self::Execution { task_id, error } => write!(f, "task {task_id}: {error}"),
        }
    }
}

impl<E: Error + 'static> Error for BlockError<E> {
    fn source(&self) -> Option<&(dyn Error + 'static)> {
        match self {
            Self::DuplicateTaskId(_) | Self::TooManyTransactions | Self::Unusable => None,
            Self::Worker(error) => Some(error),
            Self::Execution { error, .. } => Some(error),
        }
    }
}

/// Execute `(TaskID, transaction)` pairs in slice order, then apply accepted writes.
///
/// The store must return stable values and have no external writers during this call.
/// Each transaction observes all earlier writes through a private overlay. Duplicate
/// keys retain their slice order for application and use their last value for reads.
/// Errors leave the store unchanged. A panic during final application can leave a
/// partial prefix; `CommitStore` does not provide rollback. No worker threads are used.
pub fn execute_sequential<S, E>(
    store: &S,
    executor: &mut E,
    tasks: &[(TaskID, E::Transaction)],
) -> Result<Vec<E::Output>, BlockError<E::Error>>
where
    S: CommitStore,
    S::Value: Clone,
    E: BlockStmExecutor<S>,
{
    let mut ids = HashSet::new();
    for (id, _) in tasks {
        if !ids.insert(*id) {
            return Err(BlockError::DuplicateTaskId(*id));
        }
    }
    let mut overlay = HashMap::new();
    let mut outputs = Vec::with_capacity(tasks.len());
    let mut batches = Vec::with_capacity(tasks.len());
    for (id, transaction) in tasks {
        let mut read = |object| {
            Ok(overlay
                .get(&object)
                .cloned()
                .or_else(|| store.store_read(&object)))
        };
        let (output, writes) = executor
            .execute(transaction, &mut BlockStmReadView { read: &mut read })
            .map_err(|error| BlockError::Execution {
                task_id: *id,
                error,
            })?;
        for (object, value) in &writes {
            overlay.insert(*object, value.clone());
        }
        outputs.push(output);
        batches.push(writes);
    }
    for ((id, _), writes) in tasks.iter().zip(batches) {
        store.store_apply(*id, &writes);
    }
    Ok(outputs)
}
