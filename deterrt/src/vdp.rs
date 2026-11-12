//! Payload-free dependency passing: only `wait` and `signal`. Each name has one signal and one
//! waiter at a worker, and either may arrive first.
pub use crate::remote::RemoteVdp;
use crate::{ObjId, ObjectVersion, WorkerId, INITIAL_VERSION};
use std::collections::HashMap;
use std::future::Future;
use std::sync::{Arc, Mutex};
use tokio::sync::Notify;

pub trait VersionedDependencyPassing: Send + Sync + 'static {
    /// Returns once `dependency`, produced at worker `source`, is installed and ready here.
    // Spelling out the returned future keeps it Send for generic Tokio worker code.
    fn wait(&self, dependency: ObjectVersion, source: WorkerId) -> impl Future<Output = ()> + Send;
    fn signal(&self, dependency: ObjectVersion);
}

#[derive(Default)]
pub struct LocalVdp {
    signals: Mutex<HashMap<ObjectVersion, Arc<Notify>>>,
}

impl LocalVdp {
    /// Objects that start at this worker are ready at the initial version.
    pub(crate) fn initial(objects: &[ObjId]) -> Self {
        let local = Self::default();
        for &object in objects {
            local.signal(ObjectVersion {
                object,
                version: INITIAL_VERSION,
            });
        }
        local
    }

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
    async fn wait(&self, dependency: ObjectVersion, _: WorkerId) {
        self.notification(dependency).notified().await;
        self.signals.lock().unwrap().remove(&dependency);
    }
    fn signal(&self, dependency: ObjectVersion) {
        self.notification(dependency).notify_one();
    }
}
