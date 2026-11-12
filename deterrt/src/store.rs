use crate::task::Object;
use crate::{ObjId, Version, INITIAL_VERSION};
use dashmap::DashMap;
use rustc_hash::FxBuildHasher;

/// A worker's store: each object's value, `None` if absent, with its version. The runtime
/// owns access sequencing; callers must not mutate its stores out of band.
pub trait CommitStore: Send + Sync + 'static {
    type Value: Send + 'static;
    /// An object never committed is absent at the initial version.
    fn read(&self, object: ObjId) -> (Version, Option<Self::Value>);
    /// Store each object's value at its version.
    fn commit(&self, objects: &[Object<Self::Value>]);
}

pub struct MemoryStore<V> {
    objects: DashMap<ObjId, (Version, Option<V>), FxBuildHasher>,
}

impl<V> MemoryStore<V> {
    /// The given values at the initial version.
    pub fn new(values: impl IntoIterator<Item = (ObjId, V)>) -> Self {
        let initial = |(object, value)| (object, (INITIAL_VERSION, Some(value)));
        Self {
            objects: values.into_iter().map(initial).collect(),
        }
    }
}

impl<V: Clone + Send + Sync + 'static> CommitStore for MemoryStore<V> {
    type Value = V;
    fn read(&self, object: ObjId) -> (Version, Option<V>) {
        let stored = self.objects.get(&object);
        stored.map_or((INITIAL_VERSION, None), |stored| stored.clone())
    }
    fn commit(&self, objects: &[Object<V>]) {
        for (id, value) in objects {
            self.objects.insert(id.object, (id.version, value.clone()));
        }
    }
}
