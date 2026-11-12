use crate::task::{AssignedTask, Dependency, DeterTask, TaskPlan};
use crate::{Error, ObjId, ObjectVersion, WorkerId, INITIAL_VERSION};
use dashmap::DashMap;
use rustc_hash::FxBuildHasher;
use std::collections::HashMap;
use std::sync::Arc;

/// One map per consumer worker. For each of its inputs produced on another worker: the worker
/// that produces it, or that holds the initial version. The planner's insert stands for sending
/// the entry with the task; the consumer's `wait` takes it.
pub(crate) type Sources = Arc<Vec<DashMap<ObjectVersion, WorkerId, FxBuildHasher>>>;

/// Owned by the sequential dispatcher/coordinator. A worker only takes its entries of `sources`.
pub struct Planner {
    workers: usize,
    next_task: u64,
    latest: HashMap<ObjId, (u64, WorkerId)>,
    pub(crate) sources: Sources,
}

impl Planner {
    pub(crate) fn new(workers: usize, owners: &[(ObjId, WorkerId)]) -> Result<Self, Error> {
        let mut latest = HashMap::new();
        for &(object, owner) in owners {
            if owner >= workers {
                return Err(Error::UnknownWorker(owner));
            }
            if latest.insert(object, (INITIAL_VERSION, owner)).is_some() {
                return Err(Error::DuplicateObject(object));
            }
        }
        Ok(Self {
            workers,
            next_task: 0,
            latest,
            sources: Arc::new((0..workers).map(|_| DashMap::default()).collect()),
        })
    }

    /// Validation precedes mutation: rejected registration leaves the planner unchanged.
    pub fn register<T: DeterTask>(
        &mut self,
        task: T,
        worker: WorkerId,
    ) -> Result<AssignedTask<T>, Error> {
        if worker >= self.workers {
            return Err(Error::UnknownWorker(worker));
        }
        let mut dependencies: Vec<Dependency> = Vec::new();
        for &object in task.accesses() {
            if dependencies.iter().any(|d| d.input.object == object) {
                return Err(Error::DuplicateObject(object));
            }
            let version = self
                .latest
                .get(&object)
                .ok_or(Error::UnknownObject(object))?
                .0;
            dependencies.push(Dependency {
                input: ObjectVersion { object, version },
                output: ObjectVersion {
                    object,
                    version: version + 1,
                },
            });
        }
        let plan = Arc::new(TaskPlan {
            invocation: self.next_task,
            worker,
            dependencies,
        });
        for dep in &plan.dependencies {
            let latest = (dep.output.version, worker);
            let previous = self.latest.insert(dep.input.object, latest);
            if let Some((_, source)) = previous.filter(|p| p.1 != worker) {
                self.sources[worker].insert(dep.input, source);
            }
        }
        self.next_task += 1;
        Ok(AssignedTask { plan, task })
    }
}
