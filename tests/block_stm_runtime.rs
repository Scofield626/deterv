#![cfg(feature = "aptos-block-stm")]
use deterv::unverified_rt::block_stm::{
    execute_sequential, executor_fn, AttemptError, AttemptResult, BlockError, BlockStmReadView,
    BlockStmRuntime,
};
use deterv::unverified_rt::{CommitStore, ObjId, TaskID};

const KEY: ObjId = ObjId { id: 0 };

#[derive(Default)]
struct Store(dashmap::DashMap<ObjId, u64>);

impl CommitStore for Store {
    type Value = u64;

    fn store_read(&self, key: &ObjId) -> Option<u64> {
        self.0.get(key).map(|entry| *entry)
    }

    fn store_apply(&self, _: TaskID, writes: &[(ObjId, u64)]) {
        for &(key, value) in writes {
            self.0.insert(key, value);
        }
    }
}

fn increment(
    amount: &u64,
    view: &mut BlockStmReadView<'_, Store>,
) -> AttemptResult<u64, u64, String> {
    let value = view.get(KEY)?.unwrap_or(0) + amount;
    std::thread::yield_now();
    Ok((value, vec![(KEY, value)]))
}

fn tasks(count: usize) -> Vec<(TaskID, u64)> {
    (0..count)
        .map(|index| ((count - index) as u64, 1))
        .collect()
}

#[test]
fn parallel_blocks_match_the_sequential_runner_and_reuse_executors() {
    for workers in [1, 2, 4] {
        let mut runtime =
            BlockStmRuntime::new(Store::default(), workers.try_into().unwrap(), || {
                executor_fn(increment)
            });
        let reference = Store::default();
        for _ in 0..4 {
            let expected =
                execute_sequential(&reference, &mut executor_fn(increment), &tasks(64)).unwrap();
            let output = runtime.run_block(tasks(64)).unwrap();
            assert_eq!(output.results, expected);
            assert_eq!(runtime.store().store_read(&KEY), reference.store_read(&KEY));
            assert!(output.stats.executions >= 64);
            assert!(output.stats.validations >= 64);
            if workers == 1 {
                assert_eq!(output.stats.executions, 64);
                assert_eq!(output.stats.aborts, 0);
            }
        }
        assert!(runtime.run_block(vec![]).unwrap().results.is_empty());
    }
}

#[test]
fn duplicate_ids_are_rejected_without_poisoning_the_runtime() {
    let mut runtime = BlockStmRuntime::new(Store::default(), 2.try_into().unwrap(), || {
        executor_fn(increment)
    });
    assert!(matches!(
        runtime.run_block(vec![(1, 1), (1, 1)]),
        Err(BlockError::DuplicateTaskId(1))
    ));
    assert_eq!(runtime.run_block(tasks(2)).unwrap().results, [1, 2]);
}

#[test]
fn fatal_failure_and_panic_leave_storage_unchanged_and_disable_reuse() {
    for panic in [false, true] {
        let mut runtime = BlockStmRuntime::new(Store::default(), 3.try_into().unwrap(), || {
            executor_fn(
                move |fail: &bool,
                      view: &mut BlockStmReadView<'_, Store>|
                      -> AttemptResult<u64, (), String> {
                    if *fail {
                        assert!(!panic, "worker failure");
                        return Err(AttemptError::Failed("executor failure".into()));
                    }
                    let value = view.get(KEY)?.unwrap_or(0) + 1;
                    Ok(((), vec![(KEY, value)]))
                },
            )
        });
        let error = runtime.run_block(vec![(8, false), (9, true)]).unwrap_err();
        if panic {
            assert!(matches!(error, BlockError::Worker(_)));
            assert!(error.to_string().contains("worker failure"));
        } else {
            assert!(matches!(error, BlockError::Execution { task_id: 9, .. }));
        }
        assert_eq!(runtime.store().store_read(&KEY), None);
        assert!(matches!(
            runtime.run_block(vec![]),
            Err(BlockError::Unusable)
        ));
    }
}
