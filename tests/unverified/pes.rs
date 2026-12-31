use std::sync::atomic::{AtomicU64, Ordering};
use std::sync::Arc;
use std::time::Duration;

use deterv::unverified::pes::{spawn_task, VersionedDependencyController};
use deterv::unverified::{ObjId, SeqNum};

/// Diamond DAG test: T1 → {T2, T3} → T4
///
/// Two objects (A, B). T1 writes both at version 2 (initial).
/// T2 reads A at version 3, T3 reads B at version 3.
/// T4 reads both at version 4 (waits for T2 and T3).
///
/// An atomic counter records the order of execution; we verify that
/// T1 runs before T2/T3, and T2/T3 run before T4.
#[tokio::test]
async fn diamond_dag_ordering() {
    let mut controller = VersionedDependencyController::new();

    let obj_a = ObjId::new(1);
    let obj_b = ObjId::new(2);

    // Tracks execution order: each task records its position.
    let counter = Arc::new(AtomicU64::new(0));
    let order = Arc::new([const { AtomicU64::new(0) }; 4]);

    // T1: version 2 (initial) on both objects
    let c = counter.clone();
    let o = order.clone();
    let id = controller.next_task_id();
    let t1 = spawn_task(
        &mut controller,
        vec![(obj_a, SeqNum::new(2)), (obj_b, SeqNum::new(2))],
        id,
        move || async move {
            let pos = c.fetch_add(1, Ordering::SeqCst);
            o[0].store(pos, Ordering::SeqCst);
        },
    );

    // T2: version 3 on object A only
    let c = counter.clone();
    let o = order.clone();
    let id = controller.next_task_id();
    let t2 = spawn_task(
        &mut controller,
        vec![(obj_a, SeqNum::new(3))],
        id,
        move || async move {
            let pos = c.fetch_add(1, Ordering::SeqCst);
            o[1].store(pos, Ordering::SeqCst);
        },
    );

    // T3: version 3 on object B only
    let c = counter.clone();
    let o = order.clone();
    let id = controller.next_task_id();
    let t3 = spawn_task(
        &mut controller,
        vec![(obj_b, SeqNum::new(3))],
        id,
        move || async move {
            let pos = c.fetch_add(1, Ordering::SeqCst);
            o[2].store(pos, Ordering::SeqCst);
        },
    );

    // T4: version 4 on both objects — must wait for T2 and T3
    let c = counter.clone();
    let o = order.clone();
    let id = controller.next_task_id();
    let t4 = spawn_task(
        &mut controller,
        vec![(obj_a, SeqNum::new(4)), (obj_b, SeqNum::new(4))],
        id,
        move || async move {
            let pos = c.fetch_add(1, Ordering::SeqCst);
            o[3].store(pos, Ordering::SeqCst);
        },
    );

    // Wait for all tasks
    t1.await.unwrap();
    t2.await.unwrap();
    t3.await.unwrap();
    t4.await.unwrap();

    let t1_pos = order[0].load(Ordering::SeqCst);
    let t2_pos = order[1].load(Ordering::SeqCst);
    let t3_pos = order[2].load(Ordering::SeqCst);
    let t4_pos = order[3].load(Ordering::SeqCst);

    // T1 must run before T2 and T3
    assert!(
        t1_pos < t2_pos,
        "T1 ({t1_pos}) must run before T2 ({t2_pos})"
    );
    assert!(
        t1_pos < t3_pos,
        "T1 ({t1_pos}) must run before T3 ({t3_pos})"
    );

    // T4 must run after T2 and T3
    assert!(
        t4_pos > t2_pos,
        "T4 ({t4_pos}) must run after T2 ({t2_pos})"
    );
    assert!(
        t4_pos > t3_pos,
        "T4 ({t4_pos}) must run after T3 ({t3_pos})"
    );
}

/// Regression: a task listing one object twice must not drop its own next slot.
#[tokio::test(flavor = "multi_thread", worker_threads = 2)]
async fn duplicate_object_versions_do_not_deadlock() {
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
    tokio::time::sleep(Duration::from_millis(10)).await;
    let id = controller.next_task_id();
    let t2 = spawn_task(
        &mut controller,
        vec![(obj, SeqNum::new(3))],
        id,
        move || async move {},
    );
    t1.await.unwrap();
    let res = tokio::time::timeout(Duration::from_millis(300), t2).await;
    assert!(res.is_ok(), "t2 timed out: likely deadlocked");
}
