use std::collections::HashMap;
use std::sync::Mutex;

use deterv::unverified_rt::{CommitStore, ObjId};

#[derive(Default)]
pub struct Store(pub Mutex<HashMap<ObjId, u64>>);

impl From<HashMap<ObjId, u64>> for Store {
    fn from(values: HashMap<ObjId, u64>) -> Self {
        Self(Mutex::new(values))
    }
}

impl CommitStore for Store {
    type Value = u64;

    fn store_read(&self, object: &ObjId) -> Option<u64> {
        self.0.lock().unwrap().get(object).copied()
    }

    fn store_apply(&self, _task_id: u64, writes: &[(ObjId, u64)]) {
        self.0.lock().unwrap().extend(writes.iter().copied());
    }
}
