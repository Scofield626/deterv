#![cfg(feature = "aptos-block-stm")]
use std::collections::BTreeMap;
use std::sync::{mpsc, Arc, Mutex};
use std::time::Duration;

use deterv::unverified_rt::block_stm::{
    executor_fn, AttemptError, AttemptResult, BlockError, BlockStmReadView, BlockStmRuntime,
};
use deterv::unverified_rt::{CommitStore, ObjId, TaskID};

type Value = Option<u64>;
type Batch = Vec<(ObjId, Value)>;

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
enum Operation {
    Read,
    Write(Value),
    Increment,
}

struct Transaction {
    key: ObjId,
    operation: Operation,
}

fn execute(
    tx: &Transaction,
    view: &mut BlockStmReadView<'_, Store>,
) -> AttemptResult<Value, Value, ()> {
    if let Operation::Write(value) = tx.operation {
        let writes = vec![(tx.key, value)];
        return Ok((None, writes));
    }
    let observed = view.get(tx.key)?.flatten();
    std::thread::yield_now();
    // Aptos full-value reads reuse the captured value throughout an attempt.
    assert_eq!(view.get(tx.key)?.flatten(), observed);
    let writes = if matches!(tx.operation, Operation::Increment) {
        vec![(tx.key, Some(observed.unwrap_or(0) + 1))]
    } else {
        vec![]
    };
    Ok((observed, writes))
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
                            operation: [
                                Operation::Read,
                                Operation::Write(Some(random % 32)),
                                Operation::Write(None),
                                Operation::Increment,
                            ][((random >> 16) % 4) as usize],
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
            // Compute expected results directly from the map, independently of the executor above.
            for (task_id, tx) in &tasks {
                let old = expected.get(&tx.key).copied().flatten();
                let (observed, writes) = match tx.operation {
                    Operation::Read => (old, vec![]),
                    Operation::Write(value) => (None, vec![(tx.key, value)]),
                    Operation::Increment => (old, vec![(tx.key, Some(old.unwrap_or(0) + 1))]),
                };
                expected.extend(writes.iter().copied());
                receipts.push(observed);
                batches.push((*task_id, writes));
            }
            let output = runtime.run_block(tasks).unwrap();
            assert_eq!(output.results, receipts, "seed={seed}, workers={workers}");
            assert_eq!(*runtime.store().values.lock().unwrap(), expected);
            assert_eq!(*runtime.store().batches.lock().unwrap(), batches);
        }
        assert!(runtime.run_block(vec![]).unwrap().results.is_empty());
    }
}

#[test]
fn duplicate_ids_are_rejected_without_poisoning_the_runtime() {
    let mut runtime = BlockStmRuntime::new(Store::default(), 2.try_into().unwrap(), || {
        executor_fn(execute)
    });
    let read = |id| {
        let key = ObjId { id: 0 };
        (
            id,
            Transaction {
                key,
                operation: Operation::Read,
            },
        )
    };
    assert!(matches!(
        runtime.run_block(vec![read(1), read(1)]),
        Err(BlockError::DuplicateTaskId(1))
    ));
    assert_eq!(
        runtime.run_block(vec![read(1), read(2)]).unwrap().results,
        [None, None]
    );
}

#[test]
fn worker_panic_leaves_storage_unchanged_and_disables_reuse() {
    let mut runtime = BlockStmRuntime::new(Store::default(), 3.try_into().unwrap(), || {
        executor_fn(
            |fail: &bool,
             _: &mut BlockStmReadView<'_, Store>|
             -> AttemptResult<Value, (), String> {
                assert!(!fail, "worker failure");
                Ok(((), vec![(ObjId { id: 0 }, Some(1))]))
            },
        )
    });
    let error = runtime.run_block(vec![(8, false), (9, true)]).unwrap_err();
    assert!(matches!(error, BlockError::Worker(_)));
    assert!(error.to_string().contains("worker failure"));
    assert!(runtime.store().batches.lock().unwrap().is_empty());
    assert!(matches!(
        runtime.run_block(vec![]),
        Err(BlockError::Unusable)
    ));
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
                    Ok((None, vec![(key, Some(0)), (key, Some(1))]))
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
        [
            (
                9,
                vec![(ObjId { id: 0 }, Some(0)), (ObjId { id: 0 }, Some(1))]
            ),
            (2, vec![])
        ]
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
    // Allow time to process the error while the other callback remains blocked.
    let early_completion = completion.recv_timeout(Duration::from_millis(100));
    release.send(()).unwrap();
    assert!(matches!(
        early_completion,
        Err(mpsc::RecvTimeoutError::Timeout)
    ));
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
fn application_panic_disables_reuse() {
    struct PanickingStore;
    impl CommitStore for PanickingStore {
        type Value = u64;
        fn store_read(&self, _: &ObjId) -> Option<Self::Value> {
            None
        }
        fn store_apply(&self, _: TaskID, _: &[(ObjId, Self::Value)]) {
            panic!("application failure")
        }
    }
    let mut runtime = BlockStmRuntime::new(PanickingStore, 2.try_into().unwrap(), || {
        executor_fn(
            |_: &(), _: &mut BlockStmReadView<'_, PanickingStore>| -> AttemptResult<u64, (), ()> {
                Ok(((), vec![(ObjId { id: 0 }, 1)]))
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
