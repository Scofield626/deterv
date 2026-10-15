use crate::framework::types::ObjId;
use crate::verified_optimistic_rt::{run_epoch, ReadView};
use crate::verified_rt::{TrustedPool, VersionedStore};
use std::sync::{Arc, Mutex};

pub fn run() {
    let pool = TrustedPool::new(3);
    let calls = Arc::new(Mutex::new([0; 6]));
    let tasks: Vec<_> = (0..6)
        .map(|index| {
            let calls = calls.clone();
            move |view: &mut ReadView<VersionedStore<u64>>| {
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
    let output = run_epoch(VersionedStore::new(), &pool, tasks).unwrap();
    let (store, results) = (output.store, output.results);
    assert_eq!(results, [0, 1, 10, 1, 4, 5]);
    assert_eq!(*calls.lock().unwrap(), [1, 2, 2, 2, 1, 1]);
    assert_eq!(store.read(&ObjId { id: 0 }), Some(9));
    assert_eq!(store.read(&ObjId { id: 1 }), Some(10));
    assert_eq!(store.read(&ObjId { id: 2 }), None);
    // Shared reads retry after read-only commits; a disjoint read stays valid.
    let calls = Arc::new(Mutex::new([0; 4]));
    let tasks = (0..4)
        .map(|index| {
            let calls = calls.clone();
            move |view: &mut ReadView<VersionedStore<u64>>| {
                calls.lock().unwrap()[index] += 1;
                let id = if index == 3 { 1 } else { 0 };
                (view.get(ObjId { id }), vec![])
            }
        })
        .collect();
    let results = run_epoch(VersionedStore::new(), &pool, tasks)
        .unwrap()
        .results;
    assert_eq!(results, [None; 4]);
    assert_eq!(*calls.lock().unwrap(), [1, 2, 2, 1]);
    type Task = fn(&mut ReadView<VersionedStore<u64>>) -> ((), Vec<(ObjId, u64)>);
    let empty = run_epoch(VersionedStore::new(), &pool, Vec::<Task>::new())
        .unwrap()
        .results;
    assert!(empty.is_empty());
    pool.shutdown();
    storage_versions();
    releases_storage();
}

fn storage_versions() {
    use crate::framework::store::VersionedCommitStore;
    use crate::framework::types::INITIAL_VERSION;
    let x = ObjId { id: 0 };
    let absent = ObjId { id: 1 };
    let mut store = VersionedStore::new();
    store.insert(x, 7);
    assert_eq!(store.read_versioned(&x), (Some(7), INITIAL_VERSION));
    store.commit_versioned(0, &vec![(x, 8), (x, 9)], &vec![x, absent]);
    assert_eq!(store.read_versioned(&x), (Some(9), INITIAL_VERSION + 1));
    assert_eq!(store.read_versioned(&absent), (None, INITIAL_VERSION + 1));
    store.commit_versioned(1, &vec![], &vec![absent]);
    assert_eq!(store.version(&absent), INITIAL_VERSION + 2);
    assert_eq!(store.version(&x), INITIAL_VERSION + 1);
    store.reset_versions();
    assert_eq!(store.read_versioned(&x), (Some(9), INITIAL_VERSION));
    assert_eq!(store.read_versioned(&absent), (None, INITIAL_VERSION));
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Failure {
    None,
    InitialCallback,
    RetryCallback,
    Read,
    Commit,
    Reset,
}

struct DropStore {
    inner: VersionedStore<u64>,
    drops: Arc<std::sync::atomic::AtomicUsize>,
    failure: Failure,
}

impl Drop for DropStore {
    fn drop(&mut self) {
        self.drops.fetch_add(1, std::sync::atomic::Ordering::SeqCst);
    }
}

// Failure injection is runtime-only; it is not a verified storage implementation.
vstd::prelude::verus! {

#[verifier::external]
impl crate::framework::store::VersionedCommitStore for DropStore {
    type Value = u64;

    spec fn versions(&self) -> vstd::imap::IMap<ObjId, crate::framework::types::SeqNum> {
        self.inner.versions()
    }

    spec fn values(&self) -> vstd::imap::IMap<ObjId, u64> {
        self.inner.values()
    }

    fn reset_versions(&mut self) {
        assert!(self.failure != Failure::Reset, "reset failure");
        self.inner.reset_versions();
    }

    fn read_versioned(&self, object: &ObjId) -> (Option<u64>, u64) {
        assert!(self.failure != Failure::Read, "storage read failure");
        self.inner.read_versioned(object)
    }

    fn version(&self, object: &ObjId) -> u64 {
        self.inner.version(object)
    }

    fn commit_versioned(&mut self, task_id: u64, writes: &Vec<(ObjId, u64)>, access: &Vec<ObjId>) {
        self.inner.commit_versioned(task_id, writes, access);
        assert!(self.failure != Failure::Commit, "storage commit failure");
    }
}

} // verus!
fn releases_storage() {
    use std::panic::{catch_unwind, AssertUnwindSafe};
    use std::sync::atomic::{AtomicUsize, Ordering};
    type EmptyTask = fn(&mut ReadView<VersionedStore<u64>>) -> ((), Vec<(ObjId, u64)>);
    let pool = TrustedPool::new(2);
    let empty = run_epoch(VersionedStore::new(), &pool, Vec::<EmptyTask>::new()).unwrap();
    let weak = Arc::downgrade(&empty.store);
    assert_eq!(Arc::strong_count(&empty.store), 1);
    drop(empty);
    assert!(weak.upgrade().is_none());

    for failure in [
        Failure::None,
        Failure::InitialCallback,
        Failure::RetryCallback,
        Failure::Read,
        Failure::Commit,
        Failure::Reset,
    ] {
        let drops = Arc::new(AtomicUsize::new(0));
        let store = DropStore {
            inner: VersionedStore::new(),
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
        let outcome = catch_unwind(AssertUnwindSafe(|| run_epoch(store, &pool, tasks)));
        match failure {
            Failure::None => {
                let output = outcome.unwrap().unwrap();
                assert_eq!(output.results, [0, 1]);
                assert_eq!(Arc::strong_count(&output.store), 1);
                let weak = Arc::downgrade(&output.store);
                drop(output);
                assert!(weak.upgrade().is_none());
            }
            Failure::Commit | Failure::Reset => assert!(outcome.is_err()),
            _ => assert!(outcome.unwrap().is_err()),
        }
        assert_eq!(drops.load(Ordering::SeqCst), 1);
    }
    pool.shutdown();
}
