use deterrt::{
    vdp::{LocalVdp, VersionedDependencyPassing},
    ObjectVersion, INITIAL_VERSION,
};
use std::future::Future;
use std::task::{Context, Waker};
use std::time::Duration;
use tokio::time::timeout;

#[tokio::test]
async fn both_notification_orders_work_and_the_initial_version_is_ready() {
    let local = LocalVdp::default();
    let at = |version| ObjectVersion { object: 1, version };
    let second = Duration::from_secs(1);

    timeout(second, local.wait(at(INITIAL_VERSION), None))
        .await
        .unwrap();

    local.signal(at(INITIAL_VERSION + 1));
    timeout(second, local.wait(at(INITIAL_VERSION + 1), None))
        .await
        .unwrap();

    let mut waiting = Box::pin(local.wait(at(INITIAL_VERSION + 2), None));
    assert!(waiting
        .as_mut()
        .poll(&mut Context::from_waker(Waker::noop()))
        .is_pending());
    local.signal(at(INITIAL_VERSION + 2));
    timeout(second, waiting).await.unwrap();
}
