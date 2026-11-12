use crate::{InvocationId, ObjId, ObjectVersion, TaskPlan, INITIAL_VERSION};
use std::collections::HashMap;
use std::sync::Mutex;

/// Storage effects. Implementations apply writes in slice order, including repeated objects.
/// The runtime owns access sequencing; callers must not mutate its stores out of band.
pub trait CommitStore: Send + Sync + 'static {
    type Value: Send + 'static;
    fn read(&self, object: ObjId) -> Option<Self::Value>;
    fn apply(&self, invocation: InvocationId, writes: &[(ObjId, Self::Value)]);
}

/// Movement of values stays out of the VDP interface. `None` transfers an absent object.
pub trait TransferStore: CommitStore {
    fn remove(&self, object: ObjId) -> Option<Self::Value>;
    fn install(&self, object: ObjId, value: Option<Self::Value>);
}

#[derive(Default)]
pub struct MemoryStore<V> {
    values: Mutex<HashMap<ObjId, V>>,
}

impl<V> MemoryStore<V> {
    pub fn new(values: impl IntoIterator<Item = (ObjId, V)>) -> Self {
        Self {
            values: Mutex::new(values.into_iter().collect()),
        }
    }
}

impl<V: Clone + Send + 'static> CommitStore for MemoryStore<V> {
    type Value = V;
    fn read(&self, object: ObjId) -> Option<V> {
        self.values.lock().unwrap().get(&object).cloned()
    }
    fn apply(&self, _: InvocationId, writes: &[(ObjId, V)]) {
        let mut values = self.values.lock().unwrap();
        for (object, value) in writes {
            values.insert(*object, value.clone());
        }
    }
}

impl<V: Clone + Send + 'static> TransferStore for MemoryStore<V> {
    fn remove(&self, object: ObjId) -> Option<V> {
        self.values.lock().unwrap().remove(&object)
    }
    fn install(&self, object: ObjId, value: Option<V>) {
        let mut values = self.values.lock().unwrap();
        match value {
            Some(value) => {
                values.insert(object, value);
            }
            None => {
                values.remove(&object);
            }
        }
    }
}

/// Records ownership even for absent objects. Protected by the surrounding wait/commit/signal
/// protocol. Debug builds also check that an exact version is being used; release builds keep
/// `versions` empty and never lock it.
pub(crate) struct ResidentStore<S: CommitStore> {
    pub store: S,
    versions: Mutex<HashMap<ObjId, u64>>,
}

impl<S: CommitStore> ResidentStore<S> {
    pub fn new(store: S, objects: &[ObjId]) -> Self {
        let held = objects.iter().filter(|_| cfg!(debug_assertions));
        Self {
            store,
            versions: Mutex::new(held.map(|&o| (o, INITIAL_VERSION)).collect()),
        }
    }
    pub fn check(&self, d: ObjectVersion) {
        debug_assert_eq!(
            self.versions.lock().unwrap().get(&d.object),
            Some(&d.version),
            "dependency signaled before its exact version was installed"
        );
    }
    pub fn commit(&self, plan: &TaskPlan, writes: &[(ObjId, S::Value)]) {
        self.store.apply(plan.invocation, writes);
        if cfg!(debug_assertions) {
            let mut versions = self.versions.lock().unwrap();
            for dep in &plan.dependencies {
                versions.insert(dep.output.object, dep.output.version);
            }
        }
    }
}

impl<S: TransferStore> ResidentStore<S> {
    pub fn take(&self, d: ObjectVersion) -> Option<S::Value> {
        debug_assert_eq!(
            self.versions.lock().unwrap().remove(&d.object),
            Some(d.version)
        );
        self.store.remove(d.object)
    }
    pub fn install(&self, d: ObjectVersion, value: Option<S::Value>) {
        self.store.install(d.object, value);
        debug_assert_eq!(
            self.versions.lock().unwrap().insert(d.object, d.version),
            None,
            "cannot overwrite a held object"
        );
    }
}
