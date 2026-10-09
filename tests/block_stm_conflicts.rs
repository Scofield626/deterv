use std::collections::BTreeMap;
use std::sync::{mpsc, Arc, Mutex};
use std::time::Duration;

use deterv::unverified_rt::block_stm::{
    executor_fn, AttemptError, AttemptResult, BlockError, BlockStmReadView, BlockStmRuntime,
};
use deterv::unverified_rt::{CommitStore, ObjId, TaskID};

type Value = Option<u64>;
type Batch = Vec<(ObjId, Value)>;
type Receipt = (Value, Batch);

#[derive(Default)]
struct Store {
    values: Mutex<BTreeMap<ObjId, Value>>,
    batches: Mutex<Vec<(TaskID, Batch)>>,
}

impl CommitStore for Store {
    type Value = Value;

    fn store_read(&self, key: &ObjId) -> Option<Value> {
        self.values.lock().unwrap().get(key).copied()
    }

    fn store_apply(&self, id: TaskID, writes: &[(ObjId, Value)]) {
        self.values.lock().unwrap().extend(writes.iter().copied());
        self.batches.lock().unwrap().push((id, writes.to_vec()));
    }
}

#[derive(Clone, Copy)]
struct Transaction {
    key: ObjId,
    mode: u64,
    value: u64,
}

fn execute(
    tx: &Transaction,
    view: &mut BlockStmReadView<'_, Store>,
) -> AttemptResult<Value, Receipt, ()> {
    let observed = if tx.mode == 0 {
        None
    } else {
        view.get(tx.key)?.flatten()
    };
    std::thread::yield_now();
    let value = observed.unwrap_or(0).wrapping_add(tx.value);
    let writes = match tx.mode {
        0 => vec![(tx.key, Some(tx.value))],
        1 => vec![],
        2 => vec![(tx.key, Some(value))],
        3 => {
            let target = ObjId { id: value % 8 };
            let prior = view.get(target)?.flatten().unwrap_or(0);
            vec![(target, Some(prior)), (target, Some(prior + 1))]
        }
        4 => vec![(tx.key, None)],
        _ => {
            // A changed predecessor can change both the reads and the write set.
            if value % 2 == 0 {
                let target = ObjId {
                    id: (value + 1) % 8,
                };
                vec![(target, view.get(target)?.flatten())]
            } else {
                vec![]
            }
        }
    };
    // Repeated observations must all validate, even when publication occurs between reads.
    if tx.mode != 0 {
        assert!(view
            .get(tx.key)?
            .is_none_or(|v| v.is_none_or(|n| n < u64::MAX)));
    }
    Ok(((observed, writes.clone()), writes))
}

#[test]
fn generated_blocks_match_an_independent_map_and_exact_application_trace() {
    for workers in [1, 2, 4] {
        let mut runtime =
            BlockStmRuntime::new(Store::default(), workers.try_into().unwrap(), || {
                executor_fn(execute)
            });
        for seed in 0..32_u64 {
            let mut random = seed;
            let tasks: Vec<_> = (0..96)
                .map(|index| {
                    random = random.wrapping_mul(6364136223846793005).wrapping_add(1);
                    (
                        200 - index,
                        Transaction {
                            key: ObjId {
                                id: (random >> 32) % 8,
                            },
                            mode: (random >> 16) % 6,
                            value: random % 32,
                        },
                    )
                })
                .collect();
            let initial = BTreeMap::from([(ObjId { id: 2 }, Some(7)), (ObjId { id: 5 }, None)]);
            *runtime.store().values.lock().unwrap() = initial.clone();
            runtime.store().batches.lock().unwrap().clear();
            let mut expected = initial;
            let mut receipts = vec![];
            let mut batches = vec![];
            for (task_id, tx) in &tasks {
                let tx = *tx;
                let old = if tx.mode == 0 {
                    None
                } else {
                    expected.get(&tx.key).copied().flatten()
                };
                let sum = old.unwrap_or(0).wrapping_add(tx.value);
                let writes = match tx.mode {
                    0 => vec![(tx.key, Some(tx.value))],
                    1 => vec![],
                    2 => vec![(tx.key, Some(sum))],
                    3 => {
                        let target = ObjId { id: sum % 8 };
                        let prior = expected.get(&target).copied().flatten().unwrap_or(0);
                        vec![(target, Some(prior)), (target, Some(prior + 1))]
                    }
                    4 => vec![(tx.key, None)],
                    _ if sum % 2 == 0 => {
                        let target = ObjId { id: (sum + 1) % 8 };
                        vec![(target, expected.get(&target).copied().flatten())]
                    }
                    _ => vec![],
                };
                expected.extend(writes.iter().copied());
                receipts.push((old, writes.clone()));
                batches.push((*task_id, writes));
            }
            let output = runtime.run_block(tasks).unwrap();
            assert_eq!(output.results, receipts, "seed={seed}, workers={workers}");
            assert_eq!(*runtime.store().values.lock().unwrap(), expected);
            assert_eq!(*runtime.store().batches.lock().unwrap(), batches);
        }
    }
}

#[test]
fn an_earlier_writer_forces_retry_and_changes_the_accepted_write_set() {
    let (read, observed) = mpsc::channel();
    let observed = Arc::new(Mutex::new(observed));
    let mut runtime = BlockStmRuntime::new(Store::default(), 2.try_into().unwrap(), || {
        let read = read.clone();
        let observed = observed.clone();
        executor_fn(
            move |first: &bool,
                  view: &mut BlockStmReadView<'_, Store>|
                  -> AttemptResult<Value, Value, ()> {
                let key = ObjId { id: 0 };
                if *first {
                    observed
                        .lock()
                        .unwrap()
                        .recv_timeout(Duration::from_secs(5))
                        .unwrap();
                    Ok((None, vec![(key, Some(1))]))
                } else {
                    let value = view.get(key)?.flatten();
                    if value.is_none() {
                        read.send(()).unwrap();
                    }
                    let writes = if value.is_none() {
                        vec![(ObjId { id: 1 }, Some(9))]
                    } else {
                        vec![]
                    };
                    Ok((value, writes))
                }
            },
        )
    });
    let output = runtime.run_block(vec![(9, true), (2, false)]).unwrap();
    assert_eq!(output.results, [None, Some(1)]);
    assert!(output.stats.aborts >= 1);
    assert_eq!(runtime.store().store_read(&ObjId { id: 1 }), None);
    assert_eq!(
        *runtime.store().batches.lock().unwrap(),
        [(9, vec![(ObjId { id: 0 }, Some(1))]), (2, vec![])]
    );
}

#[test]
fn failure_waits_for_in_flight_bodies_before_returning() {
    let (started, running) = mpsc::channel();
    let (failed, failure) = mpsc::channel();
    let (release, gate) = mpsc::channel();
    let running = Arc::new(Mutex::new(running));
    let gate = Arc::new(Mutex::new(gate));
    let mut runtime = BlockStmRuntime::new(Store::default(), 2.try_into().unwrap(), || {
        let (started, failed, running, gate) = (
            started.clone(),
            failed.clone(),
            running.clone(),
            gate.clone(),
        );
        executor_fn(
            move |fail: &bool,
                  _: &mut BlockStmReadView<'_, Store>|
                  -> AttemptResult<Value, (), ()> {
                if *fail {
                    running
                        .lock()
                        .unwrap()
                        .recv_timeout(Duration::from_secs(5))
                        .unwrap();
                    failed.send(()).unwrap();
                    Err(AttemptError::Failed(()))
                } else {
                    started.send(()).unwrap();
                    gate.lock()
                        .unwrap()
                        .recv_timeout(Duration::from_secs(5))
                        .unwrap();
                    Ok(((), vec![(ObjId { id: 0 }, Some(1))]))
                }
            },
        )
    });
    let (finished, completion) = mpsc::channel();
    let worker = std::thread::spawn(move || {
        let result = runtime.run_block(vec![(0, false), (1, true)]);
        finished.send(()).unwrap();
        (runtime, result)
    });
    failure.recv_timeout(Duration::from_secs(5)).unwrap();
    assert!(matches!(
        completion.try_recv(),
        Err(mpsc::TryRecvError::Empty)
    ));
    release.send(()).unwrap();
    completion.recv_timeout(Duration::from_secs(5)).unwrap();
    let (mut runtime, result) = worker.join().unwrap();
    assert!(matches!(
        result,
        Err(BlockError::Execution { task_id: 1, .. })
    ));
    assert!(runtime.store().batches.lock().unwrap().is_empty());
    assert!(matches!(
        runtime.run_block(vec![]),
        Err(BlockError::Unusable)
    ));
}

#[test]
fn application_panic_disables_reuse_and_values_need_not_be_sync() {
    // Cell is Send but not Sync. The runtime only shares it behind its state lock.
    struct PanickingStore;
    impl CommitStore for PanickingStore {
        type Value = std::cell::Cell<u64>;
        fn store_read(&self, _: &ObjId) -> Option<Self::Value> {
            None
        }
        fn store_apply(&self, _: TaskID, _: &[(ObjId, Self::Value)]) {
            panic!("application failure")
        }
    }
    let mut runtime = BlockStmRuntime::new(PanickingStore, 2.try_into().unwrap(), || {
        executor_fn(
            |_: &(),
             _: &mut BlockStmReadView<'_, PanickingStore>|
             -> AttemptResult<std::cell::Cell<u64>, (), ()> {
                Ok(((), vec![(ObjId { id: 0 }, std::cell::Cell::new(1))]))
            },
        )
    });
    assert!(std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
        runtime.run_block(vec![(0, ())])
    }))
    .is_err());
    assert!(matches!(
        runtime.run_block(vec![]),
        Err(BlockError::Unusable)
    ));
}
