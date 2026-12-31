//! Payload-free dependency passing: only `wait` and `signal`. Each name has one signal and one
//! waiter at a worker, and either may arrive first.
pub use crate::remote::RemoteVdp;
use crate::{ObjectVersion, WorkerId, INITIAL_VERSION};
use dashmap::DashMap;
use rustc_hash::FxBuildHasher;
use std::future::Future;
use std::sync::Arc;
use tokio::sync::Notify;

pub trait VersionedDependencyPassing: Send + Sync + 'static {
    /// `source` is the worker that produces `dependency`, if it is not this one.
    fn wait(&self, dependency: ObjectVersion, source: Option<WorkerId>)
        -> impl Future<Output = ()>;
    fn signal(&self, dependency: ObjectVersion);
}

#[derive(Default)]
pub struct LocalVdp {
    signals: DashMap<ObjectVersion, Arc<Notify>, FxBuildHasher>,
}

impl LocalVdp {
    fn notification(&self, dependency: ObjectVersion) -> Arc<Notify> {
        self.signals.entry(dependency).or_default().clone()
    }
}

impl VersionedDependencyPassing for LocalVdp {
    /// Every worker holds the initial version, so only later versions are waited for.
    async fn wait(&self, dependency: ObjectVersion, _: Option<WorkerId>) {
        if dependency.version > INITIAL_VERSION {
            self.notification(dependency).notified().await;
            self.signals.remove(&dependency);
        }
    }
    fn signal(&self, dependency: ObjectVersion) {
        self.notification(dependency).notify_one();
    }
}
