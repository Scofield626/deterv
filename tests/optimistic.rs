use std::collections::HashMap;
use std::sync::Mutex;

use deterv::unverified_rt::optimistic::{EpochError, OptimisticRuntime, ReadView};
use deterv::unverified_rt::{CommitStore, ObjId};

type Writes = Vec<(ObjId, u64)>;

struct Store {
    values: Mutex<HashMap<ObjId, u64>>,
    commits: Mutex<Vec<(u64, Writes)>>,
}

impl Store {
    fn new(values: impl IntoIterator<Item = (ObjId, u64)>) -> Self {
        Self {
            values: Mutex::new(values.into_iter().collect()),
            commits: Mutex::new(Vec::new()),
        }
    }
}

impl CommitStore for Store {
    type Value = u64;

    fn store_read(&self, object: &ObjId) -> Option<u64> {
        self.values.lock().unwrap().get(object).copied()
    }

    fn store_apply(&self, task_id: u64, writes: &[(ObjId, u64)]) {
        self.values.lock().unwrap().extend(writes.iter().copied());
        self.commits
            .lock()
            .unwrap()
            .push((task_id, writes.to_vec()));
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
            .map(|index| (index, vec![(object(1), index), (object(1), index + 1)]))
            .collect::<Vec<_>>()
    );
}

#[tokio::test]
async fn retry_failure_reports_committed_prefix_and_prevents_reuse() {
    let mut runtime = OptimisticRuntime::new(Store::new([]), 2.try_into().unwrap());
    let tasks: Vec<_> = (0..2)
        .map(|index| {
            move |view: &mut ReadView<'_, Store>| {
                if index == 1 {
                    assert!(view.get(object(0)).is_none(), "retry failed");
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
async fn storage_receives_empty_writes_and_epoch_local_task_ids() {
    let mut runtime = OptimisticRuntime::new(Store::new([]), 1.try_into().unwrap());
    for expected in 0..2 {
        let epoch = runtime
            .run_epoch(vec![
                |view: &mut ReadView<'_, Store>| {
                    let old = view.get(object(0)).unwrap_or(0);
                    (old, vec![(object(0), old + 1)])
                },
                |view: &mut ReadView<'_, Store>| (view.get(object(0)).unwrap_or(0), vec![]),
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
            (1, vec![]),
            (0, vec![(object(0), 2)]),
            (1, vec![]),
        ]
    );
}

#[tokio::test]
async fn values_need_neither_clone_nor_sync() {
    // Cell makes this owned value Send but not Sync; Value has no Clone impl.
    struct Value(std::cell::Cell<u64>);
    struct OwnedStore(Store);

    impl CommitStore for OwnedStore {
        type Value = Value;

        fn store_read(&self, object: &ObjId) -> Option<Value> {
            self.0.store_read(object).map(|value| Value(value.into()))
        }

        fn store_apply(&self, task_id: u64, writes: &[(ObjId, Value)]) {
            let writes: Vec<_> = writes
                .iter()
                .map(|(id, value)| (*id, value.0.get()))
                .collect();
            self.0.store_apply(task_id, &writes);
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
