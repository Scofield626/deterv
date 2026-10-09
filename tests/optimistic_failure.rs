use std::collections::HashMap;
use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::{mpsc, Arc};
use std::time::Duration;

use deterv::unverified_rt::optimistic::{EpochError, OptimisticRuntime, ReadView};
use deterv::unverified_rt::{CommitStore, ObjId};

#[path = "support/optimistic.rs"]
mod support;
use support::Store;

#[tokio::test]
async fn speculative_failure_drains_workers_without_committing() {
    let (started_tx, started_rx) = mpsc::channel();
    let (release_tx, release_rx) = mpsc::channel();
    let finished = Arc::new(AtomicBool::new(false));
    let (failed_tx, failed_rx) = tokio::sync::oneshot::channel();
    let failed_tx = std::sync::Mutex::new(Some(failed_tx));
    let mut runtime = OptimisticRuntime::new(Store::default(), 2.try_into().unwrap());
    // Box only here to allow different callback types in one batch.
    type Task = Box<dyn Fn(&mut ReadView<'_, Store>) -> ((), Vec<(ObjId, u64)>) + Send>;
    let worker_finished = finished.clone();
    let tasks: Vec<Task> = vec![
        Box::new(move |_| {
            started_rx.recv_timeout(Duration::from_secs(5)).unwrap();
            failed_tx.lock().unwrap().take().unwrap().send(()).unwrap();
            panic!("speculative failure");
        }),
        Box::new(move |_| {
            started_tx.send(()).unwrap();
            release_rx.recv_timeout(Duration::from_secs(5)).unwrap();
            worker_finished.store(true, Ordering::SeqCst);
            ((), vec![(ObjId::new(0), 9)])
        }),
    ];
    let error = {
        let run = runtime.run_epoch(tasks);
        tokio::pin!(run);
        tokio::select! {
            result = &mut run => panic!("returned before failure: {result:?}"),
            failed = tokio::time::timeout(Duration::from_secs(5), failed_rx) => {
                failed.unwrap().unwrap();
            },
        }
        tokio::select! {
            result = &mut run => panic!("returned before drain: {result:?}"),
            _ = tokio::time::sleep(Duration::from_millis(30)) => {},
        }
        release_tx.send(()).unwrap();
        run.await.unwrap_err()
    };
    assert!(finished.load(Ordering::SeqCst));
    assert!(matches!(
        error,
        EpochError::Worker {
            task: 0,
            committed: 0,
            ..
        }
    ));
    assert!(runtime.store().0.lock().unwrap().is_empty());
    assert!(matches!(
        runtime
            .run_epoch(vec![|_: &mut ReadView<'_, Store>| ((), vec![])])
            .await,
        Err(EpochError::Unusable)
    ));
}

#[tokio::test]
async fn cancellation_prevents_reuse_while_blocking_work_finishes() {
    let (started_tx, started_rx) = tokio::sync::oneshot::channel();
    let started_tx = std::sync::Mutex::new(Some(started_tx));
    let (release_tx, release_rx) = mpsc::channel();
    let (finished_tx, finished_rx) = tokio::sync::oneshot::channel();
    let finished_tx = std::sync::Mutex::new(Some(finished_tx));
    let mut runtime = OptimisticRuntime::new(Store::default(), 1.try_into().unwrap());
    {
        let run = runtime.run_epoch(vec![move |_: &mut ReadView<'_, Store>| {
            started_tx.lock().unwrap().take().unwrap().send(()).unwrap();
            release_rx.recv_timeout(Duration::from_secs(5)).unwrap();
            finished_tx
                .lock()
                .unwrap()
                .take()
                .unwrap()
                .send(())
                .unwrap();
            ((), vec![(ObjId::new(0), 1)])
        }]);
        tokio::pin!(run);
        tokio::select! {
            result = &mut run => panic!("unexpected completion: {result:?}"),
            _ = started_rx => {},
        }
    }
    assert!(matches!(
        runtime
            .run_epoch(vec![|_: &mut ReadView<'_, Store>| ((), vec![])])
            .await,
        Err(EpochError::Unusable)
    ));
    release_tx.send(()).unwrap();
    finished_rx.await.unwrap();
    assert!(runtime.store().0.lock().unwrap().is_empty());
}

struct PanicStore(Store);

impl CommitStore for PanicStore {
    type Value = u64;

    fn store_read(&self, object: &ObjId) -> Option<u64> {
        self.0.store_read(object)
    }

    fn store_apply(&self, task_id: u64, writes: &[(ObjId, u64)]) {
        self.0.store_apply(task_id, writes);
        panic!("write application failed");
    }
}

#[tokio::test]
async fn caught_commit_panic_leaves_runtime_unusable() {
    let object = ObjId::new(0);
    let mut runtime = OptimisticRuntime::new(
        PanicStore(Store::from(HashMap::from([(object, 7)]))),
        1.try_into().unwrap(),
    );
    // Catch the coordinator panic while retaining ownership of the runtime.
    let (mut runtime, failed) = tokio::task::spawn_blocking(move || {
        let executor = tokio::runtime::Builder::new_current_thread()
            .build()
            .unwrap();
        let result = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
            executor.block_on(
                runtime.run_epoch(vec![move |_: &mut ReadView<'_, PanicStore>| {
                    ((), vec![(object, 9)])
                }]),
            )
        }));
        (runtime, result.is_err())
    })
    .await
    .unwrap();
    assert!(failed);
    assert_eq!(runtime.store().store_read(&object), Some(9));
    assert!(matches!(
        runtime
            .run_epoch(vec![|_: &mut ReadView<'_, PanicStore>| ((), vec![])])
            .await,
        Err(EpochError::Unusable)
    ));
}

#[tokio::test]
async fn cancellation_during_retry_preserves_only_the_committed_prefix() {
    let object = ObjId::new(0);
    let mut runtime = OptimisticRuntime::new(
        Store::from(HashMap::from([(object, 0)])),
        2.try_into().unwrap(),
    );
    let (retry_tx, retry_rx) = tokio::sync::oneshot::channel();
    let retry_tx = std::sync::Mutex::new(Some(retry_tx));
    let (release_tx, release_rx) = mpsc::channel();
    type Task = Box<dyn Fn(&mut ReadView<'_, Store>) -> (u64, Vec<(ObjId, u64)>) + Send>;
    let tasks: Vec<Task> = vec![
        Box::new(move |_| (0, vec![(object, 1)])),
        Box::new(move |view| {
            let value = view.get(object).unwrap();
            if value == 1 {
                retry_tx.lock().unwrap().take().unwrap().send(()).unwrap();
                release_rx.recv_timeout(Duration::from_secs(5)).unwrap();
            }
            (value, vec![(object, value + 1)])
        }),
        Box::new(move |_| (3, vec![(object, 99)])),
    ];
    {
        let run = runtime.run_epoch(tasks);
        tokio::pin!(run);
        tokio::select! {
            result = &mut run => panic!("completed before retry release: {result:?}"),
            ready = tokio::time::timeout(Duration::from_secs(5), retry_rx) => {
                ready.unwrap().unwrap();
            },
        }
    }
    assert_eq!(runtime.store().store_read(&object), Some(1));
    assert_eq!(
        *runtime.store().1.lock().unwrap(),
        vec![(0, vec![(object, 1)])]
    );
    assert!(matches!(
        runtime
            .run_epoch(vec![|_: &mut ReadView<'_, Store>| ((), vec![])])
            .await,
        Err(EpochError::Unusable),
    ));
    release_tx.send(()).unwrap();
    // Retain the commit log, then join workers before checking for late writes.
    let commits = runtime.store().1.clone();
    drop(runtime);
    assert_eq!(*commits.lock().unwrap(), vec![(0, vec![(object, 1)])]);
}
