use crate::store::ResidentStore;
use crate::vdp::LocalVdp;
use crate::{CommitStore, DeterRt, DeterTask, Error, ObjId, Planner, Worker};
use std::sync::Arc;

/// One store shared by executor threads. An input is ready once its producer signals.
pub struct Local<S: CommitStore> {
    workers: [Arc<Worker<S, LocalVdp>>; 1],
}

impl<S: CommitStore> Local<S> {
    /// The supplied store is owned by worker 0. Objects may initially be absent.
    pub fn new(store: S, objects: &[ObjId]) -> Result<(Self, Planner), Error> {
        let owners: Vec<_> = objects.iter().map(|&object| (object, 0)).collect();
        let planner = Planner::new(1, &owners)?;
        let worker = Arc::new(Worker {
            id: 0,
            run: planner.run,
            resident: Arc::new(ResidentStore::new(store, objects)),
            dependencies: LocalVdp::initial(objects),
        });
        Ok((Self { workers: [worker] }, planner))
    }
}

impl<S: CommitStore<Value = T::Value>, T: DeterTask> DeterRt<T> for Local<S> {
    type Store = S;
    type Vdp = LocalVdp;
    fn workers(&self) -> &[Arc<Worker<S, LocalVdp>>] {
        &self.workers
    }
}
