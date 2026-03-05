use std::sync::atomic::{AtomicU64, Ordering};
use std::sync::Arc;

use deterv::runtime::{spawn_task, ObjId, SeqNum, VersionedDependencyController};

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
    let controller = Arc::new(VersionedDependencyController::new());

    let obj_a = ObjId::new(1);
    let obj_b = ObjId::new(2);

    // Tracks execution order: each task records its position.
    let counter = Arc::new(AtomicU64::new(0));
    let order = Arc::new([const { AtomicU64::new(0) }; 4]);

    // T1: version 2 (initial) on both objects
    let c = counter.clone();
    let o = order.clone();
    let t1 = spawn_task(
        controller.clone(),
        vec![(obj_a, SeqNum::new(2)), (obj_b, SeqNum::new(2))],
        1,
        move || async move {
            let pos = c.fetch_add(1, Ordering::SeqCst);
            o[0].store(pos, Ordering::SeqCst);
        },
    );

    // T2: version 3 on object A only
    let c = counter.clone();
    let o = order.clone();
    let t2 = spawn_task(
        controller.clone(),
        vec![(obj_a, SeqNum::new(3))],
        2,
        move || async move {
            let pos = c.fetch_add(1, Ordering::SeqCst);
            o[1].store(pos, Ordering::SeqCst);
        },
    );

    // T3: version 3 on object B only
    let c = counter.clone();
    let o = order.clone();
    let t3 = spawn_task(
        controller.clone(),
        vec![(obj_b, SeqNum::new(3))],
        3,
        move || async move {
            let pos = c.fetch_add(1, Ordering::SeqCst);
            o[2].store(pos, Ordering::SeqCst);
        },
    );

    // T4: version 4 on both objects — must wait for T2 and T3
    // next_v = max(4, 4).next() = 5 for the "next" slot,
    // but prior slots are (obj_a, 4) and (obj_b, 4) which were
    // created as "next" handles by T2 (next_v=4 from max(3).next())
    // and T3 (next_v=4 from max(3).next()).
    let c = counter.clone();
    let o = order.clone();
    let t4 = spawn_task(
        controller.clone(),
        vec![(obj_a, SeqNum::new(4)), (obj_b, SeqNum::new(4))],
        4,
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

/// Independent tasks with no shared objects should all run without blocking.
#[tokio::test]
async fn independent_tasks() {
    let controller = Arc::new(VersionedDependencyController::new());
    let completed = Arc::new(AtomicU64::new(0));

    let mut handles = Vec::new();
    for i in 0..10 {
        let c = completed.clone();
        let h = spawn_task(
            controller.clone(),
            vec![(ObjId::new(100 + i), SeqNum::new(2))],
            i,
            move || async move {
                c.fetch_add(1, Ordering::SeqCst);
            },
        );
        handles.push(h);
    }

    for h in handles {
        h.await.unwrap();
    }

    assert_eq!(completed.load(Ordering::SeqCst), 10);
}

/// Linear chain: T1 → T2 → T3 on a single object.
#[tokio::test]
async fn linear_chain_ordering() {
    let controller = Arc::new(VersionedDependencyController::new());
    let obj = ObjId::new(42);
    let counter = Arc::new(AtomicU64::new(0));
    let order = Arc::new([const { AtomicU64::new(0) }; 3]);

    let c = counter.clone();
    let o = order.clone();
    let t1 = spawn_task(
        controller.clone(),
        vec![(obj, SeqNum::new(2))],
        1,
        move || async move {
            o[0].store(c.fetch_add(1, Ordering::SeqCst), Ordering::SeqCst);
        },
    );

    let c = counter.clone();
    let o = order.clone();
    let t2 = spawn_task(
        controller.clone(),
        vec![(obj, SeqNum::new(3))],
        2,
        move || async move {
            o[1].store(c.fetch_add(1, Ordering::SeqCst), Ordering::SeqCst);
        },
    );

    let c = counter.clone();
    let o = order.clone();
    let t3 = spawn_task(
        controller.clone(),
        vec![(obj, SeqNum::new(4))],
        3,
        move || async move {
            o[2].store(c.fetch_add(1, Ordering::SeqCst), Ordering::SeqCst);
        },
    );

    t1.await.unwrap();
    t2.await.unwrap();
    t3.await.unwrap();

    let p1 = order[0].load(Ordering::SeqCst);
    let p2 = order[1].load(Ordering::SeqCst);
    let p3 = order[2].load(Ordering::SeqCst);

    assert!(p1 < p2, "T1 ({p1}) before T2 ({p2})");
    assert!(p2 < p3, "T2 ({p2}) before T3 ({p3})");
}
