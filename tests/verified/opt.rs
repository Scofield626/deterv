use super::harness::{Reader, Unchecked};
use crate::framework::store::{CommitStore, Optimistic, OptimisticCommitStore, StoreHandle};
use crate::framework::types::{ObjId, TaskId};
use crate::verified::opt::{run_epoch, InMemoryOptimisticStore};
use crate::verified::pool::TrustedPool;
use std::sync::{Arc, Mutex};

pub fn run() {
    let pool = TrustedPool::new(3);
    equal_overwrite_and_new_key(&pool);
    let calls = Arc::new(Mutex::new([0; 6]));
    let tasks: Vec<_> = (0..6)
        .map(|index| {
            let calls = calls.clone();
            Unchecked(move |view: &mut Reader<u64>| {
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
            })
        })
        .collect();
    // One epoch-local committed store serves every epoch; success leaves it empty.
    let mut epoch_local_committed = empty_store();
    let mut store = Arc::new(empty_store());
    let results = run_epoch(&mut store, &mut epoch_local_committed, &pool, tasks)
        .unwrap()
        .results;
    assert_eq!(results, [0, 1, 10, 1, 4, 5]);
    assert_eq!(*calls.lock().unwrap(), [1, 2, 2, 2, 1, 1]);
    assert_eq!(store.read(&ObjId { id: 0 }), Some(9));
    assert_eq!(store.read(&ObjId { id: 1 }), Some(10));
    assert_eq!(store.read(&ObjId { id: 2 }), None);
    // A reused store keeps committed values.
    let tasks = (0..2)
        .map(|_| {
            Unchecked(|view: &mut Reader<u64>| {
                let x = ObjId { id: 0 };
                let value = view.get(x).unwrap();
                (value, vec![(x, value + 1)])
            })
        })
        .collect();
    let output = run_epoch(&mut store, &mut epoch_local_committed, &pool, tasks).unwrap();
    assert_eq!(output.results, [9, 10]);
    assert_eq!(store.read(&ObjId { id: 0 }), Some(11));
    // Read-only commits write nothing, so shared reads stay valid.
    let calls = Arc::new(Mutex::new([0; 4]));
    let tasks = (0..4)
        .map(|index| {
            let calls = calls.clone();
            Unchecked(move |view: &mut Reader<u64>| {
                calls.lock().unwrap()[index] += 1;
                let id = if index == 3 { 1 } else { 0 };
                (view.get(ObjId { id }), vec![])
            })
        })
        .collect();
    let results = run_epoch(
        &mut Arc::new(empty_store()),
        &mut epoch_local_committed,
        &pool,
        tasks,
    )
    .unwrap()
    .results;
    assert_eq!(results, [None; 4]);
    assert_eq!(*calls.lock().unwrap(), [1; 4]);
    type Task = Unchecked<fn(&mut Reader<u64>) -> ((), Vec<(ObjId, u64)>)>;
    let empty = run_epoch(
        &mut Arc::new(empty_store()),
        &mut epoch_local_committed,
        &pool,
        Vec::<Task>::new(),
    )
    .unwrap()
    .results;
    assert!(empty.is_empty());
    pool.shutdown();
    storage_operations();
    releases_storage();
}

// One writer exercises three validation cases. It overwrites x with the same value
// and creates y. Both readers of y must see the new value, even on a cache hit.
fn equal_overwrite_and_new_key(pool: &TrustedPool) {
    let x = ObjId { id: 0 };
    let y = ObjId { id: 1 };
    let initial = InMemoryOptimisticStore::new();
    initial.store_apply(0, &[(x, 7)]);
    let mut store = Arc::new(StoreHandle::new_optimistic(initial));
    let calls = Arc::new(Mutex::new([0; 4]));
    let tasks = (0..4)
        .map(|i| {
            let calls = calls.clone();
            Unchecked(move |view: &mut Reader<u64>| {
                calls.lock().unwrap()[i] += 1;
                match i {
                    0 => (None, vec![(x, 7), (y, 9)]),
                    1 | 2 => (view.get(y), vec![]),
                    _ => (view.get(x), vec![]),
                }
            })
        })
        .collect();
    let output = run_epoch(&mut store, &mut empty_store(), pool, tasks).unwrap();
    assert_eq!(store.read(&y), Some(9));
    assert_eq!(output.results, [None, Some(9), Some(9), Some(7)]);
    // A value comparison alone would skip the retry of the last reader.
    assert_eq!(*calls.lock().unwrap(), [1, 2, 2, 2]);
}

fn empty_store() -> StoreHandle<InMemoryOptimisticStore<u64>, Optimistic> {
    StoreHandle::new_optimistic(InMemoryOptimisticStore::new())
}

fn storage_operations() {
    let [x, y, z, absent] = [0, 1, 2, 3].map(|id| ObjId { id });
    let mut store = InMemoryOptimisticStore::<u64>::new();
    // Duplicate writes apply in order, so the last one wins.
    store.store_apply(0, &[(x, 7), (x, 8)]);
    store.store_write(1, &y, 3);
    assert_eq!(store.store_read(&x), Some(8));
    assert_eq!(store.store_read(&y), Some(3));
    assert!(store.store_contains(&x));
    assert_eq!(store.store_read(&absent), None);
    assert!(!store.store_contains(&absent));
    // Merge overwrites x, adds z, keeps y, and leaves the source empty.
    let mut epoch_local_committed = InMemoryOptimisticStore::new();
    epoch_local_committed.store_write(2, &x, 9);
    epoch_local_committed.store_write(3, &z, 4);
    store.store_merge(&mut epoch_local_committed);
    assert_eq!(
        [x, y, z, absent].map(|object| store.store_read(&object)),
        [Some(9), Some(3), Some(4), None]
    );
    assert_eq!(
        [x, z].map(|object| epoch_local_committed.store_contains(&object)),
        [false; 2]
    );
    // Clearing through the handle removes every object.
    let mut store = StoreHandle::new_optimistic(store);
    store.clear();
    assert_eq!([x, y, z].map(|object| store.read(&object)), [None; 3]);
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
    }

    fn store_read(&self, obj: &ObjId) -> Option<u64> {
        assert!(self.failure != Failure::Read, "storage read failure");
        self.inner.store_read(obj)
    }
}

impl OptimisticCommitStore for DropStore {
    fn store_contains(&mut self, obj: &ObjId) -> bool {
        self.inner.store_contains(obj)
    }

    fn store_write(&mut self, task_id: TaskId, obj: &ObjId, value: u64) {
        self.inner.store_write(task_id, obj, value);
        assert!(self.failure != Failure::Commit, "storage commit failure");
    }

    fn store_clear(&mut self) {
        self.inner.store_clear()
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
        let later_calls = Arc::new(AtomicUsize::new(0));
        let tasks = (0..3)
            .map(|index| {
                let later_calls = later_calls.clone();
                Unchecked(move |view: &mut Reader<u64>| {
                    let x = ObjId { id: 0 };
                    if index == 0 {
                        return (0, vec![(x, 1)]);
                    }
                    if index == 2 {
                        later_calls.fetch_add(1, Ordering::SeqCst);
                        return (2, vec![(ObjId { id: 1 }, 2)]);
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
                })
            })
            .collect();
        // Epoch-local commits fail, possibly while later tasks still speculate.
        let mut epoch_local_committed = StoreHandle::new_optimistic(DropStore {
            inner: InMemoryOptimisticStore::new(),
            drops: Arc::new(AtomicUsize::new(0)),
            failure: if failure == Failure::Commit {
                failure
            } else {
                Failure::None
            },
        });
        let mut store = Arc::new(StoreHandle::new_optimistic(store));
        let outcome = catch_unwind(AssertUnwindSafe(|| {
            run_epoch(&mut store, &mut epoch_local_committed, &pool, tasks)
        }));
        match failure {
            Failure::None => assert_eq!(outcome.unwrap().unwrap().results, [0, 1, 2]),
            Failure::Commit | Failure::Merge => assert!(outcome.is_err()),
            _ => {
                assert!(outcome.unwrap().is_err());
                // Returning Err must drain later jobs without committing their writes.
                assert_eq!(later_calls.load(Ordering::SeqCst), 1);
                assert_eq!(Arc::strong_count(&store), 1);
                assert_eq!(epoch_local_committed.read(&ObjId { id: 0 }), Some(1));
                assert_eq!(epoch_local_committed.read(&ObjId { id: 1 }), None);
            }
        }
        // A storage panic can leave speculation running until the pool drains.
        pool.shutdown();
        drop(store);
        assert_eq!(drops.load(Ordering::SeqCst), 1);
    }
}
