use std::collections::BTreeMap;
use std::sync::{Arc, Mutex};

use bytes::Bytes;
use deterv::unverified_rt::{CommitStore, ObjId};
use move_binary_format::errors::VMResult;
use move_core_types::{
    account_address::AccountAddress,
    identifier::IdentStr,
    language_storage::{ModuleId, StructTag},
};
use move_vm_runtime::{RuntimeEnvironment, WithRuntimeEnvironment};
use move_vm_types::code::ModuleBytesStorage;

pub type ResourceKey = (AccountAddress, StructTag);
pub type Resources = BTreeMap<ResourceKey, Bytes>;

/// Full resource keys receive unique IDs; hashes never become object identities.
#[derive(Default)]
pub(crate) struct ResourceIds(Mutex<BTreeMap<ResourceKey, ObjId>>);

impl ResourceIds {
    pub(crate) fn intern(&self, key: ResourceKey) -> ObjId {
        let mut ids = self.0.lock().unwrap();
        let next = ObjId {
            id: ids.len().try_into().expect("too many Move resources"),
        };
        *ids.entry(key).or_insert(next)
    }
}

/// In-memory resources. Clones share state; do not write through aliases during a block.
#[derive(Clone, Default)]
pub struct MoveStore {
    pub(crate) ids: Arc<ResourceIds>,
    values: Arc<Mutex<BTreeMap<ObjId, Bytes>>>,
}

impl MoveStore {
    pub fn new(resources: Resources) -> Self {
        let store = Self::default();
        store.reset(&resources);
        store
    }

    /// Reset between completed blocks. Resource IDs remain stable for existing executors.
    pub fn reset(&self, resources: &Resources) {
        let values = resources
            .iter()
            .map(|(key, value)| (self.ids.intern(key.clone()), value.clone()))
            .collect();
        *self.values.lock().unwrap() = values;
    }

    pub fn snapshot(&self) -> Resources {
        let ids = self.ids.0.lock().unwrap();
        let values = self.values.lock().unwrap();
        ids.iter()
            .filter_map(|(key, id)| values.get(id).map(|value| (key.clone(), value.clone())))
            .collect()
    }
}

impl CommitStore for MoveStore {
    // Inner None is a deletion, distinct from an object with no speculative version.
    type Value = Option<Bytes>;

    fn store_read(&self, object: &ObjId) -> Option<Self::Value> {
        self.values.lock().unwrap().get(object).cloned().map(Some)
    }

    fn store_apply(&self, _: u64, writes: &[(ObjId, Self::Value)]) {
        let mut values = self.values.lock().unwrap();
        for (object, value) in writes {
            if let Some(value) = value {
                values.insert(*object, value.clone());
            } else {
                values.remove(object);
            }
        }
    }
}

/// Immutable bytecode shared by workers. Publishing and upgrades require a separate adapter.
#[derive(Clone)]
pub struct Modules {
    bytes: Arc<BTreeMap<ModuleId, Bytes>>,
    environment: RuntimeEnvironment,
}

impl Modules {
    pub fn new(bytes: BTreeMap<ModuleId, Bytes>) -> Self {
        Self {
            bytes: Arc::new(bytes),
            environment: RuntimeEnvironment::new([]),
        }
    }
}

impl ModuleBytesStorage for Modules {
    fn fetch_module_bytes(
        &self,
        address: &AccountAddress,
        name: &IdentStr,
    ) -> VMResult<Option<Bytes>> {
        Ok(self
            .bytes
            .get(&ModuleId::new(*address, name.to_owned()))
            .cloned())
    }
}

impl WithRuntimeEnvironment for Modules {
    fn runtime_environment(&self) -> &RuntimeEnvironment {
        &self.environment
    }
}
