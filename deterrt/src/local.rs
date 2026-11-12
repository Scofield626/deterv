use crate::lifecycle::Worker;
use crate::store::ResidentStore;
use crate::vdp::LocalVdp;
use crate::{CommitStore, DeterRt, Error, ObjId, Planner};
use std::sync::Arc;

/// One store shared by executor threads. An input is ready once its producer signals.
pub type Local<S> = DeterRt<S, LocalVdp>;

impl<S: CommitStore> Local<S> {
    /// The supplied store is owned by worker 0. Objects may initially be absent.
    pub fn new(store: S, objects: &[ObjId]) -> Result<(Self, Planner), Error> {
        let owners: Vec<_> = objects.iter().map(|&object| (object, 0)).collect();
        let planner = Planner::new(1, &owners)?;
        let worker = Arc::new(Worker {
            resident: Arc::new(ResidentStore::new(store, objects)),
            dependencies: LocalVdp::initial(objects),
        });
        let runtime = Self {
            run: planner.run,
            workers: vec![worker],
            handlers: Vec::new(),
        };
        Ok((runtime, planner))
    }
}
