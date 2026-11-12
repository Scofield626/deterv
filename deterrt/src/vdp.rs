//! The PDF's payload-free interface. Each name has one signal and one waiter at a worker.
//! Either may arrive first. This primitive does not establish storage readiness on its own.
pub use crate::remote::RemoteVdp;
use crate::ObjectVersion;
use std::collections::HashMap;
use std::future::Future;
use std::sync::{Arc, Mutex};
use tokio::sync::Notify;

pub trait VersionedDependencyPassing: Send + Sync + 'static {
    // Spelling out the returned future keeps it Send for generic Tokio worker code.
    fn wait(&self, dependency: ObjectVersion) -> impl Future<Output = ()> + Send;
    fn signal(&self, dependency: ObjectVersion);
}

#[derive(Default)]
pub struct LocalVdp {
    signals: Mutex<HashMap<ObjectVersion, Arc<Notify>>>,
}

impl LocalVdp {
    fn notification(&self, dependency: ObjectVersion) -> Arc<Notify> {
        self.signals
            .lock()
            .unwrap()
            .entry(dependency)
            .or_default()
            .clone()
    }
}

impl VersionedDependencyPassing for LocalVdp {
    async fn wait(&self, dependency: ObjectVersion) {
        self.notification(dependency).notified().await;
        self.signals.lock().unwrap().remove(&dependency);
    }
    fn signal(&self, dependency: ObjectVersion) {
        self.notification(dependency).notify_one();
    }
}
