use super::super::{executor_fn, AttemptResult, ObjId};
use super::*;

struct Store;
impl CommitStore for Store {
    type Value = u64;
    fn store_read(&self, _: &ObjId) -> Option<u64> {
        Some(10)
    }
    fn store_apply(&self, _: TaskID, _: &[(ObjId, u64)]) {
        panic!("application belongs to the coordinator")
    }
}

#[test]
fn upstream_scheduler_drives_parallel_counter_blocks() {
    for workers in [1, 2, 4] {
        let tasks: Vec<_> = (0..128).map(|i| (1000 - i, ())).collect();
        let mut data = BlockStmData::new(tasks.len());
        let scheduler = Scheduler::new(tasks.len() as u32);
        let counters = BlockStmCounters::default();
        std::thread::scope(|scope| {
            for _ in 0..workers {
                scope.spawn(|| {
                    let mut executor = executor_fn(
                        |_: &(),
                         view: &mut BlockStmReadView<'_, Store>|
                         -> AttemptResult<u64, u64, ()> {
                            let value = view.get(ObjId::new(0))?.unwrap() + 1;
                            std::thread::yield_now();
                            Ok((value, vec![(ObjId::new(0), value)]))
                        },
                    );
                    run_worker(
                        &mut executor,
                        &Store,
                        &tasks,
                        &scheduler,
                        &data,
                        &counters,
                        workers * workers + tasks.len() + 30,
                    )
                    .unwrap();
                });
            }
        });
        let stats = counters.snapshot(data.dependency_waits.load(Ordering::Relaxed));
        assert!(stats.executions >= tasks.len());
        assert!(stats.validations >= tasks.len());
        if workers == 1 {
            assert_eq!(stats.aborts, 0);
            assert_eq!(stats.dependency_waits, 0);
        }
        for (index, (value, writes)) in data.take_outputs().into_iter().enumerate() {
            assert_eq!(value, 11 + index as u64);
            assert_eq!(writes, [(ObjId::new(0), value)]);
        }
    }
}
