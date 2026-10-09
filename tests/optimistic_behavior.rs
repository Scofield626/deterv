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
        for seed in 0_u64..32 {
            let mut random = seed;
            let mut sequential = HashMap::from([(object(0), seed)]);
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
                let expected: Vec<_> = tasks
                    .iter()
                    .map(|task| {
                        let (result, writes) = task.execute(|key| sequential.get(&key).copied());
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
                assert!(output.retries <= 48);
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
