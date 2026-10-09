use std::cell::RefCell;
use std::collections::HashSet;
use std::sync::{mpsc, Arc, Condvar, Mutex};
use std::thread::{self, ThreadId};
use std::time::Duration;

use deterv::unverified_rt::optimistic::{OptimisticRuntime, ReadView};
use deterv::unverified_rt::ObjId;

#[path = "support/optimistic.rs"]
mod support;
use support::Store;

struct ExitSignal(mpsc::Sender<ThreadId>);

impl Drop for ExitSignal {
    fn drop(&mut self) {
        let _ = self.0.send(thread::current().id());
    }
}

thread_local! {
    static EXIT: RefCell<Option<ExitSignal>> = const { RefCell::new(None) };
}

#[test]
fn workers_persist_across_epochs_and_retries_until_runtime_drop() {
    let workers = 4;
    let (exited_tx, exited_rx) = mpsc::channel();
    // Construction does not require a Tokio executor. Its blocking-pool limit
    // must not restrict the runtime-owned workers.
    let mut runtime = OptimisticRuntime::new(Store::default(), workers.try_into().unwrap());
    let executor = tokio::runtime::Builder::new_current_thread()
        .max_blocking_threads(1)
        .build()
        .unwrap();
    let mut original_threads = HashSet::new();
    for epoch in 0..3 {
        let gate = Arc::new((Mutex::new(0), Condvar::new()));
        let tasks = (0..workers)
            .map(|_| {
                let gate = gate.clone();
                let exited_tx = exited_tx.clone();
                move |_: &mut ReadView<'_, Store>| {
                    EXIT.with(|signal| {
                        let mut signal = signal.borrow_mut();
                        if signal.is_none() {
                            *signal = Some(ExitSignal(exited_tx.clone()));
                        }
                    });
                    let (entered, ready) = &*gate;
                    let mut entered = entered.lock().unwrap();
                    *entered += 1;
                    ready.notify_all();
                    let (entered, _) = ready
                        .wait_timeout_while(entered, Duration::from_secs(5), |n| *n < workers)
                        .unwrap();
                    assert_eq!(*entered, workers, "workers did not execute concurrently");
                    (thread::current().id(), vec![])
                }
            })
            .collect();
        let output = executor.block_on(runtime.run_epoch(tasks)).unwrap();
        let threads: HashSet<_> = output.results.into_iter().collect();
        assert_eq!(threads.len(), workers);
        if epoch == 0 {
            original_threads = threads;
        } else {
            assert_eq!(threads, original_threads);
        }
        assert!(matches!(
            exited_rx.try_recv(),
            Err(mpsc::TryRecvError::Empty)
        ));
    }

    let calls = Arc::new(Mutex::new(Vec::new()));
    let tasks = (0..workers)
        .map(|_| {
            let calls = calls.clone();
            move |view: &mut ReadView<'_, Store>| {
                calls.lock().unwrap().push(thread::current().id());
                let key = ObjId::new(0);
                let old = view.get(key).unwrap_or(0);
                (old, vec![(key, old + 1)])
            }
        })
        .collect();
    let output = executor.block_on(runtime.run_epoch(tasks)).unwrap();
    assert_eq!(output.results, [0, 1, 2, 3]);
    assert_eq!(output.retries, workers - 1);
    let calls = calls.lock().unwrap();
    assert_eq!(calls.len(), 2 * workers - 1);
    assert!(calls.iter().all(|id| original_threads.contains(id)));
    assert!(matches!(
        exited_rx.try_recv(),
        Err(mpsc::TryRecvError::Empty)
    ));

    drop(runtime);
    let exited: HashSet<_> = exited_rx.try_iter().collect();
    assert_eq!(exited, original_threads);
}

#[tokio::test]
async fn separate_runtimes_have_separate_workers() {
    let mut first = OptimisticRuntime::new(Store::default(), 1.try_into().unwrap());
    let mut second = OptimisticRuntime::new(Store::default(), 1.try_into().unwrap());
    let task = |_: &mut ReadView<'_, Store>| (thread::current().id(), vec![]);
    let first_id = first.run_epoch(vec![task]).await.unwrap().results[0];
    let second_id = second.run_epoch(vec![task]).await.unwrap().results[0];
    assert_ne!(first_id, second_id);
    assert_eq!(
        first.run_epoch(vec![task]).await.unwrap().results[0],
        first_id
    );
    assert_eq!(
        second.run_epoch(vec![task]).await.unwrap().results[0],
        second_id
    );
}

#[tokio::test]
async fn worker_panic_keeps_its_message_and_shareable_error() {
    let mut runtime = OptimisticRuntime::new(Store::default(), 1.try_into().unwrap());
    let error = runtime
        .run_epoch(vec![|_: &mut ReadView<'_, Store>| -> ((), Vec<_>) {
            panic!("callback failed");
        }])
        .await
        .unwrap_err();
    let error: Box<dyn std::error::Error + Send + Sync> = Box::new(error);
    assert!(error.to_string().contains("callback failed"));
    assert!(format!("{error:?}").contains("callback failed"));
}
