use std::time::Duration;

use deterv::unverified_rt::{spawn_task, ObjId, SeqNum, VersionedDependencyController};

#[tokio::test(flavor = "multi_thread", worker_threads = 2)]
async fn repro_duplicate_objid_different_seq() {
    let mut controller = VersionedDependencyController::new();
    let obj = ObjId::new(1);

    let id = controller.next_task_id();
    let t1 = spawn_task(
        &mut controller,
        vec![(obj, SeqNum::new(2)), (obj, SeqNum::new(3))],
        id,
        move || async move {
            tokio::time::sleep(Duration::from_millis(100)).await;
        },
    );

    // Let t1 start.
    tokio::time::sleep(Duration::from_millis(10)).await;

    let id = controller.next_task_id();
    let t2 = spawn_task(
        &mut controller,
        vec![(obj, SeqNum::new(3))],
        id,
        move || async move {},
    );

    t1.await.unwrap();

    // This times out (deadlock) if t1's duplicate entry claimed t1's own next handoff.
    let res = tokio::time::timeout(Duration::from_millis(300), t2).await;
    assert!(res.is_ok(), "t2 timed out: likely deadlocked");
}
