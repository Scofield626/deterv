// Copyright (c) Aptos Foundation
// Licensed pursuant to the Innovation-Enabling Source Code License, available in third_party/aptos-core/LICENSE.
//! Typed KV specialization of Aptos executor.rs::worker_loop and update_on_validation.
//! The scheduler, its validation waves, and its wakeup tasks are upstream code.
use super::aptos::scheduler::{DependencyStatus, ExecutionTaskType, Scheduler, SchedulerTask};
use super::data::{BlockStmData, BlockStmReads};
use super::{BlockError, BlockStmExecutor, BlockStmReadView, CommitStore, TaskID};
use std::sync::atomic::{AtomicUsize, Ordering};

#[derive(Clone, Copy, Debug, Default)]
pub struct BlockStmStats {
    pub executions: usize,
    pub validations: usize,
    pub aborts: usize,
    pub dependency_waits: usize,
}

#[derive(Default)]
pub(super) struct BlockStmCounters {
    executions: AtomicUsize,
    validations: AtomicUsize,
    aborts: AtomicUsize,
}

impl BlockStmCounters {
    pub fn snapshot(&self, dependency_waits: usize) -> BlockStmStats {
        BlockStmStats {
            executions: self.executions.load(Ordering::Relaxed),
            validations: self.validations.load(Ordering::Relaxed),
            aborts: self.aborts.load(Ordering::Relaxed),
            dependency_waits,
        }
    }
}

/// Drive one worker through a batch using Aptos's v1 scheduling protocol.
/// Each worker owns its executor and shares the batch's scheduler and speculative data.
/// Workers execute attempts, validate reads, retry invalid attempts, and wake readers waiting on earlier writers.
/// Commit coordination accepts results in batch order; it does not apply writes to the shared store.
/// The caller applies accepted outputs after all workers finish successfully.
/// On errors or panics, the caller must halt the scheduler to release workers waiting on dependencies.
pub(super) fn run_worker<S, E>(
    executor: &mut E,
    store: &S,
    tasks: &[(TaskID, E::Transaction)],
    scheduler: &Scheduler,
    data: &BlockStmData<S::Value, E::Output>,
    counters: &BlockStmCounters,
    incarnation_limit: usize,
) -> Result<(), BlockError<E::Error>>
where
    S: CommitStore,
    S::Value: Clone + PartialEq + Sync,
    E: BlockStmExecutor<S>,
{
    // Keep follow-up tasks returned by the scheduler; Retry requests work, not transaction re-execution.
    let mut task = SchedulerTask::Retry;
    loop {
        // Bound retries as upstream does, but panic instead of requesting sequential fallback.
        if let SchedulerTask::ValidationTask(_, incarnation, _) = &task {
            assert!(
                (*incarnation as usize) <= incarnation_limit,
                "Aptos incarnation limit exceeded"
            );
        }
        // Accept the ready prefix in transaction order before dispatching more work.
        // This lock is required by upstream ExplicitSyncWrapper: only its owner may try_commit.
        while scheduler.should_coordinate_commits() {
            while let Some((index, _)) = scheduler.try_commit() {
                assert!(
                    index as usize + 1 != tasks.len()
                        || !matches!(
                            task,
                            SchedulerTask::ExecutionTask(_, _, ExecutionTaskType::Execution)
                        ),
                    "all transactions committed while an execution task remains"
                );
                scheduler.add_to_commit_queue(index);
            }
            scheduler.queueing_commits_mark_done();
        }
        // Upstream materializes outputs and revalidates here; DeterV only drains commit notifications.
        // Accepted batches stay in data for store application after all workers finish.
        while scheduler.pop_from_commit_queue().is_ok() {}
        task = match task {
            SchedulerTask::ValidationTask(index, incarnation, wave) => {
                // Match update_on_validation: only the abort winner marks estimates and schedules re-execution.
                counters.validations.fetch_add(1, Ordering::Relaxed);
                let valid = data.validate(index);
                if !valid && scheduler.try_abort(index, incarnation) {
                    counters.aborts.fetch_add(1, Ordering::Relaxed);
                    data.mark_estimates(index);
                    scheduler
                        .finish_abort(index, incarnation)
                        .expect("Aptos abort invariant")
                } else {
                    // Preserve upstream wave bookkeeping even when another worker won the abort.
                    scheduler.finish_validation(index, wave);
                    if valid {
                        scheduler.queueing_commits_arm();
                    }
                    SchedulerTask::Retry
                }
            }
            SchedulerTask::ExecutionTask(index, incarnation, ExecutionTaskType::Execution) => {
                // Run one attempt with fresh captured reads; dependency waits resume this same callback.
                counters.executions.fetch_add(1, Ordering::Relaxed);
                let mut reads = BlockStmReads::new();
                let mut read = |key| data.read(store, scheduler, index, &mut reads, key);
                let (id, transaction) = &tasks[index as usize];
                let result =
                    executor.execute(transaction, &mut BlockStmReadView { read: &mut read });
                if scheduler.has_halted() {
                    return Ok(());
                }
                let (output, writes) = result.map_err(|error| BlockError::Execution {
                    task_id: *id,
                    error,
                })?;
                // Publish speculative writes and recorded input/output before releasing dependencies via finish_execution.
                let revalidate_suffix = data
                    .publish(index, incarnation, reads, writes, output)
                    .expect("Aptos publication invariant");
                scheduler
                    .finish_execution(index, incarnation, revalidate_suffix)
                    .expect("Aptos execution invariant")
            }
            SchedulerTask::ExecutionTask(_, _, ExecutionTaskType::Wakeup(condition)) => {
                // Wake the worker blocked inside a read; do not start another transaction attempt.
                {
                    let (lock, condition) = &*condition;
                    let mut status = lock.lock();
                    *status = DependencyStatus::Resolved;
                    condition.notify_one();
                }
                scheduler.next_task()
            }
            SchedulerTask::Retry => scheduler.next_task(),
            SchedulerTask::Done => {
                // Completion or halt ends this worker; the caller handles failures and store application.
                while scheduler.pop_from_commit_queue().is_ok() {}
                return Ok(());
            }
        };
    }
}

#[cfg(test)]
#[path = "../../tests/unverified/block_stm/worker.rs"]
mod tests;
