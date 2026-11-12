use crate::{InvocationId, ObjId, ObjectVersion, TaskPlan};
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
/// protocol; the short mutex sections also check that an exact version is being used.
pub(crate) struct ResidentStore<S: CommitStore> {
    pub store: S,
    versions: Mutex<HashMap<ObjId, u64>>,
}

impl<S: CommitStore> ResidentStore<S> {
    pub fn new(store: S, initial: impl Iterator<Item = ObjectVersion>) -> Self {
        Self {
            store,
            versions: Mutex::new(initial.map(|d| (d.object, d.version)).collect()),
        }
    }
    pub fn check(&self, d: ObjectVersion) {
        assert_eq!(
            self.versions.lock().unwrap().get(&d.object),
            Some(&d.version),
            "dependency signaled before its exact version was installed"
        );
    }
    pub fn commit(&self, plan: &TaskPlan, writes: &[(ObjId, S::Value)]) {
        {
            let versions = self.versions.lock().unwrap();
            for dep in &plan.dependencies {
                assert_eq!(versions.get(&dep.input.object), Some(&dep.input.version));
            }
        }
        // Acquired dependencies exclude access to these objects until publish. Keep the
        // bookkeeping lock out of storage I/O so commits to disjoint objects can overlap.
        self.store.apply(plan.invocation, writes);
        let mut versions = self.versions.lock().unwrap();
        for dep in &plan.dependencies {
            versions.insert(dep.output.object, dep.output.version);
        }
    }
}

impl<S: TransferStore> ResidentStore<S> {
    pub fn take(&self, d: ObjectVersion) -> Option<S::Value> {
        let mut versions = self.versions.lock().unwrap();
        assert_eq!(versions.get(&d.object), Some(&d.version));
        let value = self.store.remove(d.object);
        versions.remove(&d.object);
        value
    }
    pub fn install(&self, d: ObjectVersion, value: Option<S::Value>) {
        let mut versions = self.versions.lock().unwrap();
        assert!(
            !versions.contains_key(&d.object),
            "cannot overwrite a held object"
        );
        self.store.install(d.object, value);
        versions.insert(d.object, d.version);
    }
}
