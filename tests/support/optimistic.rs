use std::collections::HashMap;
use std::sync::{Arc, Mutex};

use deterv::unverified_rt::{CommitStore, ObjId};

pub type Commit = (u64, Vec<(ObjId, u64)>);

#[derive(Default)]
pub struct Store(pub Mutex<HashMap<ObjId, u64>>, pub Arc<Mutex<Vec<Commit>>>);

impl From<HashMap<ObjId, u64>> for Store {
    fn from(values: HashMap<ObjId, u64>) -> Self {
        Self(Mutex::new(values), Arc::default())
    }
}

impl CommitStore for Store {
    type Value = u64;

    fn store_read(&self, object: &ObjId) -> Option<u64> {
        self.0.lock().unwrap().get(object).copied()
    }

    fn store_apply(&self, task_id: u64, writes: &[(ObjId, u64)]) {
        self.0.lock().unwrap().extend(writes.iter().copied());
        self.1.lock().unwrap().push((task_id, writes.to_vec()));
    }
}
