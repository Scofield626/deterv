use crate::framework::types::ObjId;
use crate::verified_optimistic_rt::{run_epoch, ReadView};
use crate::verified_rt::{InMemoryStore, TrustedPool};
use std::sync::{Arc, Mutex};

pub fn run() {
    let pool = TrustedPool::new(3);
    let calls = Arc::new(Mutex::new([0; 6]));
    let tasks: Vec<_> = (0..6)
        .map(|index| {
            let calls = calls.clone();
            move |view: &mut ReadView<InMemoryStore<u64>>| {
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
                        // Repeated reads share one metadata entry, including absent reads.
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
    let output = run_epoch(InMemoryStore::new(), &pool, tasks).unwrap();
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
            move |view: &mut ReadView<InMemoryStore<u64>>| {
                calls.lock().unwrap()[index] += 1;
                let id = if index == 3 { 1 } else { 0 };
                (view.get(ObjId { id }), vec![])
            }
        })
        .collect();
    let results = run_epoch(InMemoryStore::new(), &pool, tasks)
        .unwrap()
        .results;
    assert_eq!(results, [None; 4]);
    assert_eq!(*calls.lock().unwrap(), [1, 2, 2, 1]);
    type Task = fn(&mut ReadView<InMemoryStore<u64>>) -> ((), Vec<(ObjId, u64)>);
    let empty = run_epoch(InMemoryStore::new(), &pool, Vec::<Task>::new())
        .unwrap()
        .results;
    assert!(empty.is_empty());
    pool.shutdown();
}
