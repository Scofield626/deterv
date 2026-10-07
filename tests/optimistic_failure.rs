use std::collections::HashMap;
use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::{mpsc, Arc};
use std::time::Duration;

use deterv::unverified_rt::optimistic::{EpochError, ReadView, Runtime};
use deterv::unverified_rt::ObjId;

#[tokio::test]
async fn speculative_failure_drains_workers_without_committing() {
    let (started_tx, started_rx) = mpsc::channel();
    let (release_tx, release_rx) = mpsc::channel();
    let finished = Arc::new(AtomicBool::new(false));
    let mut runtime = Runtime::new(HashMap::new(), 2.try_into().unwrap());
    // Box only here to allow different callback types in one batch.
    type Task = Box<dyn Fn(&mut ReadView<'_, u64>) -> ((), Vec<(ObjId, u64)>) + Send>;
    let worker_finished = finished.clone();
    let tasks: Vec<Task> = vec![
        Box::new(move |_| {
            started_rx.recv_timeout(Duration::from_secs(5)).unwrap();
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
    assert!(runtime.store().is_empty());
    assert!(matches!(
        runtime
            .run_epoch(vec![|_: &mut ReadView<'_, u64>| ((), vec![])])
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
    let mut runtime = Runtime::new(HashMap::new(), 1.try_into().unwrap());
    {
        let run = runtime.run_epoch(vec![move |_: &mut ReadView<'_, u64>| {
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
            .run_epoch(vec![|_: &mut ReadView<'_, u64>| ((), vec![])])
            .await,
        Err(EpochError::Unusable)
    ));
    release_tx.send(()).unwrap();
    finished_rx.await.unwrap();
    assert!(runtime.store().is_empty());
}

struct PanicOnDrop(bool);

impl Drop for PanicOnDrop {
    fn drop(&mut self) {
        assert!(!self.0, "stored value drop failed");
    }
}

#[tokio::test]
async fn caught_commit_panic_leaves_runtime_unusable() {
    let object = ObjId::new(0);
    let mut runtime = Runtime::new(
        HashMap::from([(object, PanicOnDrop(true))]),
        1.try_into().unwrap(),
    );
    // Catch the coordinator panic while retaining ownership of the runtime.
    let (mut runtime, failed) = tokio::task::spawn_blocking(move || {
        let executor = tokio::runtime::Builder::new_current_thread()
            .build()
            .unwrap();
        let result = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
            executor.block_on(
                runtime.run_epoch(vec![move |_: &mut ReadView<'_, PanicOnDrop>| {
                    ((), vec![(object, PanicOnDrop(false))])
                }]),
            )
        }));
        (runtime, result.is_err())
    })
    .await
    .unwrap();
    assert!(failed);
    assert!(!runtime.store()[&object].0);
    assert!(matches!(
        runtime
            .run_epoch(vec![|_: &mut ReadView<'_, PanicOnDrop>| ((), vec![])])
            .await,
        Err(EpochError::Unusable)
    ));
}
