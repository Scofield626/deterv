use crate::{InvocationId, ObjId};
use dashmap::DashMap;
use rustc_hash::FxBuildHasher;

/// What a task execution needs from a worker's store. Implementations apply writes in slice
/// order, including repeated objects. The runtime owns access sequencing; callers must not
/// mutate its stores out of band.
pub trait CommitStore: Send + Sync + 'static {
    type Value: Send + 'static;
    fn read(&self, object: ObjId) -> Option<Self::Value>;
    fn apply(&self, invocation: InvocationId, writes: &[(ObjId, Self::Value)]);
}

/// What moving an object between workers adds: the source removes it and the destination
/// installs it. Only the remote backend needs this. `None` transfers an absent object.
pub trait TransferStore: CommitStore {
    fn remove(&self, object: ObjId) -> Option<Self::Value>;
    fn install(&self, object: ObjId, value: Option<Self::Value>);
}

#[derive(Default)]
pub struct MemoryStore<V> {
    values: DashMap<ObjId, V, FxBuildHasher>,
}

impl<V> MemoryStore<V> {
    pub fn new(values: impl IntoIterator<Item = (ObjId, V)>) -> Self {
        Self {
            values: values.into_iter().collect(),
        }
    }
}

impl<V: Clone + Send + Sync + 'static> CommitStore for MemoryStore<V> {
    type Value = V;
    fn read(&self, object: ObjId) -> Option<V> {
        self.values.get(&object).map(|value| value.clone())
    }
    fn apply(&self, _: InvocationId, writes: &[(ObjId, V)]) {
        for (object, value) in writes {
            self.values.insert(*object, value.clone());
        }
    }
}

impl<V: Clone + Send + Sync + 'static> TransferStore for MemoryStore<V> {
    fn remove(&self, object: ObjId) -> Option<V> {
        self.values.remove(&object).map(|entry| entry.1)
    }
    fn install(&self, object: ObjId, value: Option<V>) {
        match value {
            Some(value) => self.values.insert(object, value),
            None => self.remove(object),
        };
    }
}
