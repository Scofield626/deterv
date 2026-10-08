use std::collections::HashMap;

use deterv::unverified_rt::optimistic::{EpochError, OptimisticRuntime, ReadView};
use deterv::unverified_rt::ObjId;

fn object(id: u64) -> ObjId {
    ObjId::new(id)
}

#[tokio::test]
async fn stale_and_absent_reads_retry_in_order() {
    let mut runtime = OptimisticRuntime::new(HashMap::new(), 3.try_into().unwrap());
    let tasks: Vec<_> = (0..3)
        .map(|_| {
            |view: &mut ReadView<'_, u64>| {
                let old = view.get(object(0)).copied().unwrap_or(0);
                (old, vec![(object(0), old + 1)])
            }
        })
        .collect();
    let epoch = runtime.run_epoch(tasks).await.unwrap();
    assert_eq!(epoch.results, [0, 1, 2]);
    assert_eq!(epoch.retries, 2);
    assert_eq!(runtime.store()[&object(0)], 3);
}

#[tokio::test]
async fn shared_readers_and_blind_writers_do_not_retry() {
    let mut runtime =
        OptimisticRuntime::new(HashMap::from([(object(0), 7)]), 2.try_into().unwrap());
    let tasks: Vec<_> = (0..8)
        .map(|index| {
            move |view: &mut ReadView<'_, u64>| {
                let read = *view.get(object(0)).unwrap();
                (read, vec![(object(1), index), (object(1), index + 1)])
            }
        })
        .collect();
    let epoch = runtime.run_epoch(tasks).await.unwrap();
    assert_eq!(epoch.results, [7; 8]);
    assert_eq!(epoch.retries, 0);
    assert_eq!(runtime.store()[&object(1)], 8);
}

#[tokio::test]
async fn retry_failure_reports_committed_prefix_and_prevents_reuse() {
    let mut runtime = OptimisticRuntime::new(HashMap::new(), 2.try_into().unwrap());
    let tasks: Vec<_> = (0..2)
        .map(|index| {
            move |view: &mut ReadView<'_, u64>| {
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
    assert_eq!(runtime.store()[&object(0)], 0);
    assert!(matches!(
        runtime
            .run_epoch(vec![|_: &mut ReadView<'_, u64>| ((), vec![])])
            .await,
        Err(EpochError::Unusable)
    ));
}
