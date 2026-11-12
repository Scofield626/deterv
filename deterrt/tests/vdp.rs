use deterrt::{
    vdp::{LocalVdp, VersionedDependencyPassing},
    ObjectVersion,
};
use std::future::Future;
use std::task::{Context, Waker};
use std::time::Duration;

#[tokio::test]
async fn both_notification_orders_work() {
    let local = LocalVdp::default();
    let first = ObjectVersion {
        object: 1,
        version: 2,
    };
    let second = ObjectVersion {
        object: 1,
        version: 3,
    };

    local.signal(first);
    tokio::time::timeout(Duration::from_secs(1), local.wait(first, 0))
        .await
        .unwrap();

    let mut waiting = Box::pin(local.wait(second, 0));
    assert!(waiting
        .as_mut()
        .poll(&mut Context::from_waker(Waker::noop()))
        .is_pending());
    local.signal(second);
    tokio::time::timeout(Duration::from_secs(1), waiting)
        .await
        .unwrap();
}
