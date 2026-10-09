use std::collections::HashMap;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::{Arc, Mutex};
use std::time::{Duration, Instant};

use deterv::unverified_rt::optimistic::{OptimisticRuntime, ReadView};
use deterv::unverified_rt::{CommitStore, ObjId};

#[path = "support/optimistic.rs"]
mod support;
use support::Store;

fn object(id: u64) -> ObjId {
    ObjId::new(id)
}

#[tokio::test]
async fn replacement_reads_and_writes_determine_later_validation() {
    let mut runtime = OptimisticRuntime::new(
        Store::from(HashMap::from([(object(1), 10), (object(2), 20)])),
        4.try_into().unwrap(),
    );
    let calls = Arc::new([const { AtomicUsize::new(0) }; 4]);
    let tasks: Vec<_> = (0..4)
        .map(|index| {
            let calls = calls.clone();
            move |view: &mut ReadView<'_, Store>| {
                calls[index].fetch_add(1, Ordering::SeqCst);
                match index {
                    0 => (0, vec![(object(0), 1)]),
                    1 => {
                        let key = if view.get(object(0)).is_none() { 1 } else { 2 };
                        let value = view.get(object(key)).unwrap();
                        (value, vec![(object(key), value + 1)])
                    }
                    2 => (view.get(object(2)).unwrap(), vec![]),
                    _ => (view.get(object(1)).unwrap(), vec![]),
                }
            }
        })
        .collect();
    let output = runtime.run_epoch(tasks).await.unwrap();
    assert_eq!(output.results, [0, 20, 21, 10]);
    assert_eq!(output.retries, 2);
    assert_eq!(
        calls.each_ref().map(|n| n.load(Ordering::SeqCst)),
        [1, 2, 2, 1]
    );
    assert_eq!(runtime.store().store_read(&object(1)), Some(10));
    assert_eq!(runtime.store().store_read(&object(2)), Some(21));
}

#[tokio::test]
async fn empty_tasks_epochs_and_repeated_epochs_clear_dependencies() {
    let mut runtime = OptimisticRuntime::new(Store::default(), 1.try_into().unwrap());
    let empty = |_: &mut ReadView<'_, Store>| (42, vec![]);
    let output = runtime.run_epoch(vec![empty; 3]).await.unwrap();
    assert_eq!(output.results, [42; 3]);
    let mut tasks = vec![empty];
    tasks.clear();
    assert!(runtime.run_epoch(tasks).await.unwrap().results.is_empty());
    runtime
        .run_epoch(vec![|_: &mut ReadView<'_, Store>| {
            ((), vec![(object(0), 7)])
        }])
        .await
        .unwrap();
    let output = runtime
        .run_epoch(vec![|view: &mut ReadView<'_, Store>| {
            let first = view.get(object(0));
            let second = view.get(object(0));
            ((first.unwrap() + second.unwrap(),), vec![])
        }])
        .await
        .unwrap();
    assert_eq!(output.results, [(14,)]);
    assert_eq!(output.retries, 0);
}

#[derive(Clone, Copy)]
struct Task {
    key: u64,
    mode: u64,
    value: u64,
}

impl Task {
    fn execute(&self, mut get: impl FnMut(ObjId) -> Option<u64>) -> (u64, Vec<(ObjId, u64)>) {
        if self.mode == 0 {
            return (self.value, vec![(object(self.key), self.value)]);
        }
        let before = get(object(self.key)).unwrap_or(0);
        if self.mode == 1 {
            return (before, vec![]);
        }
        let target = (self.key + before % 5) % 17;
        let other = get(object(target)).unwrap_or(0);
        let value = before.wrapping_add(other).wrapping_add(self.value);
        let writes = vec![(object(target), 0), (object(target), value)];
        // Constructing writes must not alter a later read in this attempt.
        assert_eq!(get(object(self.key)).unwrap_or(0), before);
        (value, writes)
    }
}

#[tokio::test]
async fn randomized_epochs_match_sequential_results_and_store() {
    for workers in [1, 2, 7] {
        for initialized in [false, true] {
            for seed in 0_u64..32 {
                let mut random = seed;
                let mut sequential: HashMap<_, _> = if initialized {
                    (0..17).map(|id| (object(id), seed)).collect()
                } else {
                    HashMap::from([(object(0), seed)])
                };
                let mut runtime = OptimisticRuntime::new(
                    Store::from(sequential.clone()),
                    workers.try_into().unwrap(),
                );
                for _ in 0..3 {
                    let tasks: Vec<_> = (0..48)
                        .map(|_| {
                            random = random.wrapping_mul(6364136223846793005).wrapping_add(1);
                            Task {
                                key: random % 17,
                                mode: (random >> 32) % 4,
                                value: random >> 40,
                            }
                        })
                        .collect();
                    let mut expected_commits = Vec::new();
                    runtime.store().1.lock().unwrap().clear();
                    let expected: Vec<_> = tasks
                        .iter()
                        .enumerate()
                        .map(|(index, task)| {
                            let (result, writes) =
                                task.execute(|key| sequential.get(&key).copied());
                            expected_commits.push((index as u64, writes.clone()));
                            sequential.extend(writes);
                            result
                        })
                        .collect();
                    let callbacks = tasks
                        .into_iter()
                        .map(|task| {
                            move |view: &mut ReadView<'_, Store>| task.execute(|key| view.get(key))
                        })
                        .collect();
                    let output = runtime.run_epoch(callbacks).await.unwrap();
                    assert_eq!(output.results, expected, "seed {seed}, workers {workers}");
                    assert_eq!(
                        *runtime.store().0.lock().unwrap(),
                        sequential,
                        "seed {seed}, workers {workers}"
                    );
                    assert_eq!(*runtime.store().1.lock().unwrap(), expected_commits);
                    assert!(output.retries <= 48);
                }
            }
        }
    }
}

#[tokio::test(flavor = "current_thread")]
async fn blocking_jobs_overlap_stay_bounded_and_commit_in_input_order() {
    let active = Arc::new(AtomicUsize::new(0));
    let peak = Arc::new(AtomicUsize::new(0));
    let started = Arc::new(AtomicUsize::new(0));
    let completed = Arc::new(Mutex::new(Vec::new()));
    let tasks: Vec<_> = (0..8)
        .map(|index| {
            let (active, peak, started, completed) = (
                active.clone(),
                peak.clone(),
                started.clone(),
                completed.clone(),
            );
            move |_: &mut ReadView<'_, Store>| {
                let current = active.fetch_add(1, Ordering::SeqCst) + 1;
                peak.fetch_max(current, Ordering::SeqCst);
                started.fetch_add(1, Ordering::SeqCst);
                let deadline = Instant::now() + Duration::from_secs(5);
                // Force two blocking workers to run concurrently, and task 1 to finish first.
                while index < 2
                    && (started.load(Ordering::SeqCst) < 2
                        || (index == 0 && completed.lock().unwrap().is_empty()))
                {
                    assert!(Instant::now() < deadline, "blocking jobs did not overlap");
                    std::hint::spin_loop();
                }
                completed.lock().unwrap().push(index);
                active.fetch_sub(1, Ordering::SeqCst);
                (index, vec![(object(0), index)])
            }
        })
        .collect();
    let mut runtime = OptimisticRuntime::new(Store::default(), 2.try_into().unwrap());
    let output = runtime.run_epoch(tasks).await.unwrap();
    assert_eq!(output.results, (0..8).collect::<Vec<_>>());
    assert_eq!(runtime.store().store_read(&object(0)), Some(7));
    assert_eq!(output.retries, 0);
    assert_eq!(peak.load(Ordering::SeqCst), 2);
    assert_eq!(completed.lock().unwrap()[0], 1);
}

#[tokio::test]
async fn cross_object_reads_prevent_write_skew() {
    let mut runtime = OptimisticRuntime::new(
        Store::from(HashMap::from([(object(0), 1), (object(1), 1)])),
        2.try_into().unwrap(),
    );
    let tasks = (0..2)
        .map(|index| {
            move |view: &mut ReadView<'_, Store>| {
                let other = view.get(object(1 - index)).unwrap();
                let writes = if other == 1 {
                    vec![(object(index), 0)]
                } else {
                    vec![]
                };
                (other, writes)
            }
        })
        .collect();
    let output = runtime.run_epoch(tasks).await.unwrap();
    assert_eq!(output.results, [1, 0]);
    assert_eq!(output.retries, 1);
    assert_eq!(runtime.store().store_read(&object(0)), Some(0));
    assert_eq!(runtime.store().store_read(&object(1)), Some(1));
    assert_eq!(
        *runtime.store().1.lock().unwrap(),
        vec![(0, vec![(object(0), 0)]), (1, vec![])],
    );
}

#[tokio::test]
async fn speculation_finishes_before_any_write_is_applied() {
    let key = object(0);
    let mut runtime = OptimisticRuntime::new(
        Store::from(HashMap::from([(key, 0)])),
        2.try_into().unwrap(),
    );
    let commits = runtime.store().1.clone();
    let (writer_tx, writer_rx) = tokio::sync::oneshot::channel();
    let writer_tx = Mutex::new(Some(writer_tx));
    let (reader_tx, reader_rx) = tokio::sync::oneshot::channel();
    let reader_tx = Mutex::new(Some(reader_tx));
    let (release_tx, release_rx) = std::sync::mpsc::channel();
    type Task = Box<dyn Fn(&mut ReadView<'_, Store>) -> (u64, Vec<(ObjId, u64)>) + Send>;
    let tasks: Vec<Task> = vec![
        Box::new(move |_| {
            writer_tx.lock().unwrap().take().unwrap().send(()).unwrap();
            (0, vec![(key, 1)])
        }),
        Box::new(move |view| {
            let before = view.get(key).unwrap();
            // Gate only the speculative call. The retry observes the committed value.
            if let Some(ready) = reader_tx.lock().unwrap().take() {
                assert_eq!(before, 0);
                ready.send(()).unwrap();
                release_rx.recv_timeout(Duration::from_secs(5)).unwrap();
                assert_eq!(view.get(key), Some(0));
            }
            (before, vec![])
        }),
    ];
    let run = runtime.run_epoch(tasks);
    tokio::pin!(run);
    tokio::select! {
        result = &mut run => panic!("completed while reader was blocked: {result:?}"),
        ready = tokio::time::timeout(Duration::from_secs(5), async {
            writer_rx.await.unwrap();
            reader_rx.await.unwrap();
        }) => { ready.unwrap(); },
    }
    tokio::select! {
        result = &mut run => panic!("completed while reader was blocked: {result:?}"),
        _ = tokio::time::sleep(Duration::from_millis(30)) => {},
    }
    assert!(commits.lock().unwrap().is_empty());
    release_tx.send(()).unwrap();
    let output = run.await.unwrap();
    assert_eq!(output.results, [0, 1]);
    assert_eq!(output.retries, 1);
    assert_eq!(
        *commits.lock().unwrap(),
        vec![(0, vec![(key, 1)]), (1, vec![])]
    );
}
