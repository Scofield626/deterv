use crate::task::Object;
use crate::{ObjId, INITIAL_VERSION};
use dashmap::DashMap;
use rustc_hash::FxBuildHasher;

/// A worker's store: each object's value, `None` if absent, with its version. The runtime
/// owns access sequencing; callers must not mutate its stores out of band.
pub trait CommitStore: Send + Sync + 'static {
    type Value: Send + 'static;
    /// An object never committed is absent at the initial version.
    fn read(&self, object: ObjId) -> (Option<Self::Value>, u64);
    /// Store each object's value at its version.
    fn commit(&self, objects: &[Object<Self::Value>]);
}

#[derive(Default)]
pub struct MemoryStore<V> {
    objects: DashMap<ObjId, (Option<V>, u64), FxBuildHasher>,
}

impl<V> MemoryStore<V> {
    /// The given values at the initial version.
    pub fn new(values: impl IntoIterator<Item = (ObjId, V)>) -> Self {
        let initial = |(object, value)| (object, (Some(value), INITIAL_VERSION));
        Self {
            objects: values.into_iter().map(initial).collect(),
        }
    }
}

impl<V: Clone + Send + Sync + 'static> CommitStore for MemoryStore<V> {
    type Value = V;
    fn read(&self, object: ObjId) -> (Option<V>, u64) {
        let stored = self.objects.get(&object);
        stored.map_or((None, INITIAL_VERSION), |stored| stored.clone())
    }
    fn commit(&self, objects: &[Object<V>]) {
        for (id, value) in objects {
            self.objects.insert(id.object, (value.clone(), id.version));
        }
    }
}
