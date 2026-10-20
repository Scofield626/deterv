use std::collections::HashMap;
use std::sync::{Arc, Mutex};
use std::time::Duration;

use deterv::unverified_rt::optimistic::{EpochError, OptimisticRuntime, ReadView};
use deterv::unverified_rt::{
    CommitStore, ObjId, SeqNum, TaskID, VersionedCommitStore, INITIAL_VERSION,
};
use proptest::prelude::*;
use proptest::test_runner::FileFailurePersistence;

type Writes = Vec<(ObjId, u64)>;

#[derive(Default)]
struct Store {
    values: Mutex<HashMap<ObjId, u64>>,
    versions: Mutex<HashMap<ObjId, SeqNum>>,
    commits: Arc<Mutex<Vec<(TaskID, Writes)>>>,
}

impl Store {
    fn new(values: impl IntoIterator<Item = (ObjId, u64)>) -> Self {
        Self {
            values: Mutex::new(values.into_iter().collect()),
            versions: Mutex::default(),
            commits: Arc::default(),
        }
    }

    fn version(&self, object: &ObjId) -> SeqNum {
        let versions = self.versions.lock().unwrap();
        versions
            .get(object)
            .copied()
            .unwrap_or(SeqNum::new(INITIAL_VERSION))
    }
}

impl CommitStore for Store {
    type Value = u64;

    fn store_read(&self, object: &ObjId) -> Option<u64> {
        self.values.lock().unwrap().get(object).copied()
    }

    fn store_apply(&self, task_id: TaskID, writes: &[(ObjId, u64)]) {
        self.values.lock().unwrap().extend(writes.iter().copied());
        self.commits
            .lock()
            .unwrap()
            .push((task_id, writes.to_vec()));
    }
}

impl VersionedCommitStore for Store {
    fn store_read_versioned(&self, object: &ObjId) -> (Option<u64>, SeqNum) {
        (self.store_read(object), self.version(object))
    }

    fn store_version(&mut self, object: &ObjId) -> SeqNum {
        self.version(object)
    }

    fn store_write_advance(&mut self, task_id: TaskID, object: &ObjId, value: u64) {
        let version = self.version(object).next();
        self.versions.lock().unwrap().insert(*object, version);
        self.store_apply(task_id, &[(*object, value)]);
    }

    fn store_clear_versions(&mut self) {
        self.versions.lock().unwrap().clear();
    }

    // Only advanced objects move, together with their commit-log entries.
    fn store_merge(&mut self, overlay: &mut Self) {
        let written = std::mem::take(&mut *overlay.values.lock().unwrap());
        let advanced = std::mem::take(&mut *overlay.versions.lock().unwrap());
        let mut commits = std::mem::take(&mut *overlay.commits.lock().unwrap());
        commits.retain(|(_, writes)| writes.iter().all(|(id, _)| advanced.contains_key(id)));
        self.commits.lock().unwrap().append(&mut commits);
        for (object, version) in advanced {
            self.values.lock().unwrap().insert(object, written[&object]);
            self.versions.lock().unwrap().insert(object, version);
        }
    }
}

fn object(id: u64) -> ObjId {
    ObjId::new(id)
}

#[tokio::test]
async fn stale_and_absent_reads_retry_in_order() {
    let mut runtime = OptimisticRuntime::new(Store::new([]), 3.try_into().unwrap());
    let tasks: Vec<_> = (0..3)
        .map(|_| {
            |view: &mut ReadView<'_, Store>| {
                let old = view.get(object(0)).unwrap_or(0);
                (old, vec![(object(0), old + 1)])
            }
        })
        .collect();
    let epoch = runtime.run_epoch(tasks).await.unwrap();
    assert_eq!(epoch.results, [0, 1, 2]);
    assert_eq!(epoch.retries, 2);
    assert_eq!(runtime.store().store_read(&object(0)), Some(3));
    assert_eq!(
        *runtime.store().commits.lock().unwrap(),
        vec![
            (0, vec![(object(0), 1)]),
            (1, vec![(object(0), 2)]),
            (2, vec![(object(0), 3)]),
        ]
    );
}

#[tokio::test]
async fn shared_readers_and_blind_writers_do_not_retry() {
    let mut runtime = OptimisticRuntime::new(Store::new([(object(0), 7)]), 2.try_into().unwrap());
    let tasks: Vec<_> = (0..8)
        .map(|index| {
            move |view: &mut ReadView<'_, Store>| {
                let read = view.get(object(0)).unwrap();
                (read, vec![(object(1), index), (object(1), index + 1)])
            }
        })
        .collect();
    let epoch = runtime.run_epoch(tasks).await.unwrap();
    assert_eq!(epoch.results, [7; 8]);
    assert_eq!(epoch.retries, 0);
    assert_eq!(runtime.store().store_read(&object(1)), Some(8));
    assert_eq!(
        *runtime.store().commits.lock().unwrap(),
        (0..8)
            .flat_map(|index| [
                (index, vec![(object(1), index)]),
                (index, vec![(object(1), index + 1)]),
            ])
            .collect::<Vec<_>>()
    );
}

#[tokio::test]
async fn retry_failure_reports_committed_prefix_and_prevents_reuse() {
    let mut runtime = OptimisticRuntime::new(Store::new([]), 2.try_into().unwrap());
    let tasks: Vec<_> = (0..3)
        .map(|index| {
            move |view: &mut ReadView<'_, Store>| {
                if index == 1 {
                    assert!(view.get(object(0)).is_none(), "retry failed");
                }
                if index == 2 {
                    // Still speculating when the retry fails.
                    std::thread::sleep(Duration::from_millis(30));
                    return ((), vec![]);
                }
                ((), vec![(object(0), index)])
            }
        })
        .collect();
    let error = runtime.run_epoch(tasks).await.unwrap_err();
    assert!(matches!(
        error,
        EpochError::Worker {
            task: 1,
            committed: 1,
            ..
        }
    ));
    assert_eq!(runtime.store().store_read(&object(0)), Some(0));
    assert!(matches!(
        runtime
            .run_epoch(vec![|_: &mut ReadView<'_, Store>| ((), vec![])])
            .await,
        Err(EpochError::Unusable)
    ));
}

#[tokio::test]
async fn storage_receives_epoch_local_task_ids() {
    let mut runtime = OptimisticRuntime::new(Store::new([]), 1.try_into().unwrap());
    for expected in 0..2 {
        let epoch = runtime
            .run_epoch(vec![
                |view: &mut ReadView<'_, Store>| {
                    let old = view.get(object(0)).unwrap_or(0);
                    (old, vec![(object(0), old + 1)])
                },
                |view: &mut ReadView<'_, Store>| {
                    let old = view.get(object(0)).unwrap_or(0);
                    (old, vec![(object(1), old)])
                },
            ])
            .await
            .unwrap();
        assert_eq!(epoch.results, [expected, expected + 1]);
        assert_eq!(epoch.retries, 1);
    }
    assert_eq!(
        *runtime.store().commits.lock().unwrap(),
        vec![
            (0, vec![(object(0), 1)]),
            (1, vec![(object(1), 1)]),
            (0, vec![(object(0), 2)]),
            (1, vec![(object(1), 2)]),
        ]
    );
}

#[tokio::test]
async fn values_need_neither_clone_nor_sync() {
    // Cell makes this owned value Send but not Sync; Value has no Clone impl.
    struct Value(std::cell::Cell<u64>);
    #[derive(Default)]
    struct OwnedStore(Store);

    impl CommitStore for OwnedStore {
        type Value = Value;

        fn store_read(&self, object: &ObjId) -> Option<Value> {
            self.0.store_read(object).map(|value| Value(value.into()))
        }

        fn store_apply(&self, task_id: TaskID, writes: &[(ObjId, Value)]) {
            let writes: Vec<_> = writes
                .iter()
                .map(|(id, value)| (*id, value.0.get()))
                .collect();
            self.0.store_apply(task_id, &writes);
        }
    }

    impl VersionedCommitStore for OwnedStore {
        fn store_read_versioned(&self, object: &ObjId) -> (Option<Value>, SeqNum) {
            (self.store_read(object), self.0.version(object))
        }

        fn store_version(&mut self, object: &ObjId) -> SeqNum {
            self.0.store_version(object)
        }

        fn store_write_advance(&mut self, task_id: TaskID, object: &ObjId, value: Value) {
            self.0.store_write_advance(task_id, object, value.0.get());
        }

        fn store_clear_versions(&mut self) {
            self.0.store_clear_versions();
        }

        fn store_merge(&mut self, overlay: &mut Self) {
            self.0.store_merge(&mut overlay.0);
        }
    }

    let mut runtime = OptimisticRuntime::new(OwnedStore(Store::new([])), 2.try_into().unwrap());
    let tasks: Vec<_> = (0..2)
        .map(|_| {
            |view: &mut ReadView<'_, OwnedStore>| {
                let old = view.get(object(0)).map_or(0, |value| value.0.get());
                (old, vec![(object(0), Value((old + 1).into()))])
            }
        })
        .collect();
    let epoch = runtime.run_epoch(tasks).await.unwrap();
    assert_eq!(epoch.results, [0, 1]);
    assert_eq!(epoch.retries, 1);
    assert_eq!(runtime.store().store_read(&object(0)).unwrap().0.get(), 2);
}

#[derive(Clone, Copy, Debug)]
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

proptest! {
    #![proptest_config(ProptestConfig {
        failure_persistence: Some(Box::new(FileFailurePersistence::Direct(
            "proptest-regressions/optimistic.txt",
        ))),
        ..ProptestConfig::default()
    })]

    #[test]
    fn epochs_match_sequential_execution(
        initial in prop::collection::vec(prop::option::of(any::<u64>()), 0..=17),
        initialized in any::<bool>(),
        workers in 1usize..=7,
        batches in prop::collection::vec(prop::collection::vec(
            (0u64..17, 0u64..3, any::<u64>())
                .prop_map(|(key, mode, value)| Task { key, mode, value }),
            0..=48,
        ), 1..=4),
    ) {
        let mut sequential: HashMap<_, _> = (0..17).filter_map(|key| {
            let value = initial.get(key as usize).copied().flatten()
                .or(initialized.then_some(0));
            value.map(|value| (object(key), value))
        }).collect();
        let mut runtime = OptimisticRuntime::new(
            Store::new(sequential.clone()), workers.try_into().unwrap(),
        );
        let executor = tokio::runtime::Builder::new_current_thread().build().unwrap();
        for tasks in batches {
            let count = tasks.len();
            let mut expected_commits = Vec::new();
            runtime.store().commits.lock().unwrap().clear();
            let expected: Vec<_> = tasks.iter().enumerate().map(|(index, task)| {
                let (result, writes) = task.execute(|key| sequential.get(&key).copied());
                expected_commits.extend(writes.iter().map(|&write| (index as TaskID, vec![write])));
                sequential.extend(writes);
                result
            }).collect();
            let callbacks = tasks.into_iter().map(|task| {
                move |view: &mut ReadView<'_, Store>| task.execute(|key| view.get(key))
            }).collect();
            let output = executor.block_on(runtime.run_epoch(callbacks)).unwrap();
            prop_assert_eq!(output.results, expected);
            prop_assert_eq!(&*runtime.store().values.lock().unwrap(), &sequential);
            prop_assert_eq!(&*runtime.store().commits.lock().unwrap(), &expected_commits);
            prop_assert!(output.retries <= count.saturating_sub(1));
        }
    }
}

#[tokio::test]
async fn speculation_finishes_before_any_write_is_applied() {
    let key = object(0);
    let mut runtime = OptimisticRuntime::new(Store::new([(key, 0)]), 2.try_into().unwrap());
    let commits = runtime.store().commits.clone();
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
    assert_eq!(*commits.lock().unwrap(), vec![(0, vec![(key, 1)])]);
}

#[tokio::test]
async fn speculative_failure_discards_the_accepted_prefix() {
    let mut runtime = OptimisticRuntime::new(Store::new([]), 2.try_into().unwrap());
    type Task = Box<dyn Fn(&mut ReadView<'_, Store>) -> ((), Vec<(ObjId, u64)>) + Send>;
    let tasks: Vec<Task> = vec![
        Box::new(move |_| ((), vec![(object(0), 1)])),
        Box::new(move |_| {
            // Fail only after task 0 has had time to commit.
            std::thread::sleep(Duration::from_millis(30));
            panic!("speculation failed");
        }),
    ];
    let error = runtime.run_epoch(tasks).await.unwrap_err();
    assert!(matches!(
        error,
        EpochError::Worker {
            task: 1,
            committed: 0,
            ..
        }
    ));
    assert_eq!(runtime.store().store_read(&object(0)), None);
    assert!(runtime.store().commits.lock().unwrap().is_empty());
}

#[tokio::test]
async fn cancellation_leaves_the_store_unchanged() {
    let object = ObjId::new(0);
    let mut runtime = OptimisticRuntime::new(Store::new([(object, 0)]), 2.try_into().unwrap());
    let (blocked_tx, blocked_rx) = tokio::sync::oneshot::channel();
    let blocked_tx = Mutex::new(Some(blocked_tx));
    let (release_tx, release_rx) = std::sync::mpsc::channel();
    type Task = Box<dyn Fn(&mut ReadView<'_, Store>) -> (u64, Vec<(ObjId, u64)>) + Send>;
    let tasks: Vec<Task> = vec![
        Box::new(move |_| (0, vec![(object, 1)])),
        Box::new(move |view| {
            let value = view.get(object).unwrap();
            blocked_tx.lock().unwrap().take().unwrap().send(()).unwrap();
            release_rx.recv_timeout(Duration::from_secs(5)).unwrap();
            (value, vec![(object, value + 1)])
        }),
    ];
    {
        let run = runtime.run_epoch(tasks);
        tokio::pin!(run);
        tokio::select! {
            result = &mut run => panic!("completed while speculation was blocked: {result:?}"),
            ready = tokio::time::timeout(Duration::from_secs(5), blocked_rx) => {
                ready.unwrap().unwrap();
            },
        }
        // Let the coordinator commit task 0 to the overlay before cancelling.
        tokio::select! {
            result = &mut run => panic!("completed while speculation was blocked: {result:?}"),
            _ = tokio::time::sleep(Duration::from_millis(30)) => {},
        }
    }
    assert_eq!(runtime.store().store_read(&object), Some(0));
    assert!(runtime.store().commits.lock().unwrap().is_empty());
    assert!(matches!(
        runtime
            .run_epoch(vec![|_: &mut ReadView<'_, Store>| ((), vec![])])
            .await,
        Err(EpochError::Unusable),
    ));
    release_tx.send(()).unwrap();
    // Retain the commit log, then join workers before checking for late writes.
    let commits = runtime.store().commits.clone();
    drop(runtime);
    assert!(commits.lock().unwrap().is_empty());
}
