use crate::framework::store::{CommitStore, Optimistic, OptimisticCommitStore, StoreHandle};
use crate::framework::types::{ObjId, SeqNum, TaskId, INITIAL_VERSION};
use crate::verified_optimistic_rt::{run_epoch, InMemoryOptimisticStore, ReadView};
use crate::verified_rt::TrustedPool;
use std::sync::{Arc, Mutex};

pub fn run() {
    let pool = TrustedPool::new(3);
    let calls = Arc::new(Mutex::new([0; 6]));
    let tasks: Vec<_> = (0..6)
        .map(|index| {
            let calls = calls.clone();
            move |view: &mut ReadView<InMemoryOptimisticStore<u64>>| {
                calls.lock().unwrap()[index] += 1;
                let x = ObjId { id: 0 };
                let y = ObjId { id: 1 };
                let z = ObjId { id: 2 };
                match index {
                    0 => (0, vec![(x, 0), (x, 1)]),
                    1 => {
                        let value = view.get(x).unwrap_or(0);
                        // Retry changes both its read set and write target.
                        let target = if value == 0 { z } else { y };
                        (value, vec![(target, view.get(target).unwrap_or(0) + 10)])
                    }
                    2 => (view.get(y).unwrap_or(0), vec![]),
                    3 => {
                        // Keep both observations, including when the object is absent.
                        let value = view.get(x);
                        assert_eq!(view.get(x), value);
                        (value.unwrap_or(0), vec![])
                    }
                    4 => (4, vec![(x, 9)]),
                    _ => (5, vec![]),
                }
            }
        })
        .collect();
    // One epoch-local committed store serves every epoch; success leaves it without versions.
    let mut epoch_local_committed = versioned();
    let output = run_epoch(versioned(), &mut epoch_local_committed, &pool, tasks).unwrap();
    let (mut store, results) = (output.store, output.results);
    assert_eq!(results, [0, 1, 10, 1, 4, 5]);
    assert_eq!(*calls.lock().unwrap(), [1, 2, 2, 2, 1, 1]);
    assert_eq!(store.read(&ObjId { id: 0 }).0, Some(9));
    assert_eq!(store.read(&ObjId { id: 1 }).0, Some(10));
    assert_eq!(store.read(&ObjId { id: 2 }).0, None);
    // A reused store keeps committed values, and validation restarts from initial versions.
    store.clear_versions();
    let tasks = (0..2)
        .map(|_| {
            |view: &mut ReadView<InMemoryOptimisticStore<u64>>| {
                let x = ObjId { id: 0 };
                let value = view.get(x).unwrap();
                (value, vec![(x, value + 1)])
            }
        })
        .collect();
    let output = run_epoch(store, &mut epoch_local_committed, &pool, tasks).unwrap();
    assert_eq!(output.results, [9, 10]);
    let (value, version) = output.store.read(&ObjId { id: 0 });
    assert_eq!((value, version.value), (Some(11), INITIAL_VERSION + 2));
    // Read-only commits leave versions unchanged, so shared reads stay valid.
    let calls = Arc::new(Mutex::new([0; 4]));
    let tasks = (0..4)
        .map(|index| {
            let calls = calls.clone();
            move |view: &mut ReadView<InMemoryOptimisticStore<u64>>| {
                calls.lock().unwrap()[index] += 1;
                let id = if index == 3 { 1 } else { 0 };
                (view.get(ObjId { id }), vec![])
            }
        })
        .collect();
    let results = run_epoch(versioned(), &mut epoch_local_committed, &pool, tasks)
        .unwrap()
        .results;
    assert_eq!(results, [None; 4]);
    assert_eq!(*calls.lock().unwrap(), [1; 4]);
    type Task = fn(&mut ReadView<InMemoryOptimisticStore<u64>>) -> ((), Vec<(ObjId, u64)>);
    let empty = run_epoch(
        versioned(),
        &mut epoch_local_committed,
        &pool,
        Vec::<Task>::new(),
    )
    .unwrap()
    .results;
    assert!(empty.is_empty());
    pool.shutdown();
    storage_versions();
    releases_storage();
}

fn versioned() -> StoreHandle<InMemoryOptimisticStore<u64>, Optimistic> {
    StoreHandle::new_optimistic(InMemoryOptimisticStore::new())
}

fn storage_versions() {
    let x = ObjId { id: 0 };
    let absent = ObjId { id: 1 };
    let mut store = InMemoryOptimisticStore::<u64>::new();
    let read = |store: &InMemoryOptimisticStore<u64>, object| {
        let (value, version) = store.store_read_versioned(&object);
        (value, version.value)
    };
    store.store_apply(0, &[(x, 7)]);
    assert_eq!(read(&store, x), (Some(7), INITIAL_VERSION));
    store.store_write_advance(1, &x, 8);
    assert_eq!(read(&store, x), (Some(8), INITIAL_VERSION + 1));
    store.store_write_advance(2, &x, 9);
    assert_eq!(store.store_version(&x).value, INITIAL_VERSION + 2);
    assert_eq!(read(&store, absent), (None, INITIAL_VERSION));
    // Clearing keeps values, and later writes keep the cleared version.
    store.store_clear_versions();
    assert_eq!(read(&store, x), (Some(9), INITIAL_VERSION));
    store.store_apply(3, &[(absent, 3)]);
    assert_eq!(read(&store, absent), (Some(3), INITIAL_VERSION));
    store.store_write_advance(4, &x, 10);
    assert_eq!(store.store_version(&x).value, INITIAL_VERSION + 1);
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Failure {
    None,
    InitialCallback,
    RetryCallback,
    Read,
    Commit,
    Merge,
}

struct DropStore {
    inner: InMemoryOptimisticStore<u64>,
    drops: Arc<std::sync::atomic::AtomicUsize>,
    failure: Failure,
}

impl Drop for DropStore {
    fn drop(&mut self) {
        self.drops.fetch_add(1, std::sync::atomic::Ordering::SeqCst);
    }
}

// Failure injection is runtime-only; it is not a verified storage implementation.
impl CommitStore for DropStore {
    type Value = u64;

    fn store_apply(&self, task_id: TaskId, writes: &[(ObjId, u64)]) {
        self.inner.store_apply(task_id, writes);
        assert!(self.failure != Failure::Commit, "storage commit failure");
    }

    fn store_read(&self, obj: &ObjId) -> Option<u64> {
        self.inner.store_read(obj)
    }
}

impl OptimisticCommitStore for DropStore {
    fn store_read_versioned(&self, obj: &ObjId) -> (Option<u64>, SeqNum) {
        assert!(self.failure != Failure::Read, "storage read failure");
        self.inner.store_read_versioned(obj)
    }

    fn store_version(&mut self, obj: &ObjId) -> SeqNum {
        self.inner.store_version(obj)
    }

    fn store_write_advance(&mut self, task_id: TaskId, obj: &ObjId, value: u64) {
        self.inner.store_write_advance(task_id, obj, value);
        assert!(self.failure != Failure::Commit, "storage commit failure");
    }

    fn store_clear_versions(&mut self) {
        self.inner.store_clear_versions()
    }

    fn store_merge(&mut self, epoch_local_committed: &mut Self) {
        self.inner.store_merge(&mut epoch_local_committed.inner);
        assert!(self.failure != Failure::Merge, "storage merge failure");
    }
}

fn releases_storage() {
    use std::panic::{catch_unwind, AssertUnwindSafe};
    use std::sync::atomic::{AtomicUsize, Ordering};
    for failure in [
        Failure::None,
        Failure::InitialCallback,
        Failure::RetryCallback,
        Failure::Read,
        Failure::Commit,
        Failure::Merge,
    ] {
        let pool = TrustedPool::new(2);
        let drops = Arc::new(AtomicUsize::new(0));
        let store = DropStore {
            inner: InMemoryOptimisticStore::new(),
            drops: drops.clone(),
            failure,
        };
        let tasks = (0..2)
            .map(|index| {
                move |view: &mut ReadView<DropStore>| {
                    let x = ObjId { id: 0 };
                    if index == 0 {
                        return (0, vec![(x, 1)]);
                    }
                    let value = view.get(x).unwrap_or(0);
                    assert!(
                        failure != Failure::InitialCallback,
                        "initial callback failure"
                    );
                    assert!(
                        failure != Failure::RetryCallback || value == 0,
                        "retry callback failure"
                    );
                    (value, Vec::new())
                }
            })
            .collect();
        let outcome = catch_unwind(AssertUnwindSafe(|| {
            // Epoch-local commits fail, possibly while task 1 still speculates.
            let mut epoch_local_committed = StoreHandle::new_optimistic(DropStore {
                inner: InMemoryOptimisticStore::new(),
                drops: Arc::new(AtomicUsize::new(0)),
                failure: if failure == Failure::Commit {
                    failure
                } else {
                    Failure::None
                },
            });
            run_epoch(
                StoreHandle::new_optimistic(store),
                &mut epoch_local_committed,
                &pool,
                tasks,
            )
        }));
        match failure {
            Failure::None => assert_eq!(outcome.unwrap().unwrap().results, [0, 1]),
            Failure::Commit | Failure::Merge => assert!(outcome.is_err()),
            _ => assert!(outcome.unwrap().is_err()),
        }
        // A storage panic can leave speculation running until the pool drains.
        pool.shutdown();
        assert_eq!(drops.load(Ordering::SeqCst), 1);
    }
}
