use super::super::aptos::scheduler::{ExecutionTaskType, SchedulerTask};
use super::super::TaskID;
use super::*;

struct Store;
impl CommitStore for Store {
    type Value = Option<u64>;
    fn store_read(&self, _: &ObjId) -> Option<Self::Value> {
        Some(Some(7))
    }
    fn store_apply(&self, _: TaskID, _: &[(ObjId, Self::Value)]) {
        panic!("speculation must not apply writes")
    }
}

#[test]
fn upstream_versions_validate_and_preserve_tombstones_and_duplicate_batches() {
    let scheduler = Scheduler::new(3);
    let mut data = BlockStmData::new(3);
    let key = ObjId::new(0);
    let mut reads = BlockStmReads::new();
    assert_eq!(
        data.read(&Store, &scheduler, 1, &mut reads, key).unwrap(),
        Some(Some(7))
    );
    data.publish(1, 0, reads, vec![], 1).unwrap();
    assert!(data.validate(1));
    data.publish(
        0,
        0,
        BlockStmReads::new(),
        vec![(key, Some(10)), (key, None)],
        0,
    )
    .unwrap();
    assert!(!data.validate(1));
    let mut reads = BlockStmReads::new();
    assert_eq!(
        data.read(&Store, &scheduler, 2, &mut reads, key).unwrap(),
        Some(None)
    );
    data.publish(2, 0, reads, vec![], 2).unwrap();
    data.mark_estimates(0);
    assert!(!data.validate(2));
    data.publish(
        0,
        1,
        BlockStmReads::new(),
        vec![(key, Some(12)), (key, Some(13))],
        0,
    )
    .unwrap();
    let mut reads = BlockStmReads::new();
    assert_eq!(
        data.read(&Store, &scheduler, 1, &mut reads, key).unwrap(),
        Some(Some(13))
    );
    assert_eq!(
        data.take_outputs(),
        [
            (0, vec![(key, Some(12)), (key, Some(13))]),
            (1, vec![]),
            (2, vec![])
        ]
    );
}

#[test]
fn reads_resume_after_an_upstream_wakeup_without_restarting_the_body() {
    let scheduler = Scheduler::new(2);
    let data = BlockStmData::new(2);
    let key = ObjId::new(0);
    for _ in 0..2 {
        assert!(matches!(
            scheduler.next_task(),
            SchedulerTask::ExecutionTask(_, _, _)
        ));
    }
    data.publish(0, 0, BlockStmReads::new(), vec![(key, Some(8))], ())
        .unwrap();
    scheduler.finish_execution(0, 0, true).unwrap();
    assert!(scheduler.try_abort(0, 0));
    data.mark_estimates(0);
    assert!(matches!(
        scheduler.finish_abort(0, 0).unwrap(),
        SchedulerTask::ExecutionTask(0, 1, _)
    ));
    std::thread::scope(|scope| {
        let reader = scope.spawn(|| {
            let mut reads = BlockStmReads::new();
            data.read(&Store, &scheduler, 1, &mut reads, key).unwrap()
        });
        let deadline = std::time::Instant::now() + std::time::Duration::from_secs(5);
        while data.dependency_waits.load(Ordering::Relaxed) == 0 {
            if std::time::Instant::now() > deadline {
                scheduler.halt();
                panic!("reader did not suspend");
            }
            std::thread::yield_now();
        }
        data.publish(0, 1, BlockStmReads::new(), vec![], ())
            .unwrap();
        scheduler.finish_execution(0, 1, false).unwrap();
        loop {
            match scheduler.next_task() {
                SchedulerTask::ExecutionTask(1, 0, ExecutionTaskType::Wakeup(condition)) => {
                    let (lock, condition) = &*condition;
                    *lock.lock() = DependencyStatus::Resolved;
                    condition.notify_one();
                    break;
                }
                SchedulerTask::ValidationTask(..) | SchedulerTask::Retry => {}
                other => {
                    scheduler.halt();
                    panic!("unexpected task {other:?}")
                }
            }
            if std::time::Instant::now() > deadline {
                scheduler.halt();
                panic!("wakeup not scheduled");
            }
        }
        assert_eq!(reader.join().unwrap(), Some(Some(7)));
    });
}

#[test]
fn halt_releases_a_reader_waiting_on_an_estimate() {
    let scheduler = Scheduler::new(2);
    let data = BlockStmData::new(2);
    let key = ObjId::new(0);
    for _ in 0..2 {
        assert!(matches!(
            scheduler.next_task(),
            SchedulerTask::ExecutionTask(..)
        ));
    }
    data.publish(0, 0, BlockStmReads::new(), vec![(key, Some(8))], ())
        .unwrap();
    scheduler.finish_execution(0, 0, true).unwrap();
    assert!(scheduler.try_abort(0, 0));
    data.mark_estimates(0);
    scheduler.finish_abort(0, 0).unwrap();
    std::thread::scope(|scope| {
        let reader =
            scope.spawn(|| data.read(&Store, &scheduler, 1, &mut BlockStmReads::new(), key));
        let deadline = std::time::Instant::now() + std::time::Duration::from_secs(5);
        while data.dependency_waits.load(Ordering::Relaxed) == 0 {
            if std::time::Instant::now() > deadline {
                scheduler.halt();
                panic!("reader did not suspend");
            }
            std::thread::yield_now();
        }
        scheduler.halt();
        assert!(reader.join().unwrap().is_err());
    });
}
