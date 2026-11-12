use crate::task::{AssignedTask, Dependency, DeterTask, TaskPlan};
use crate::{Error, ObjId, ObjectVersion, WorkerId, INITIAL_VERSION};
use std::collections::HashMap;
use std::sync::Arc;

/// Owned by the sequential dispatcher/coordinator. It shares no state with the workers.
pub struct Planner {
    workers: usize,
    next_task: u64,
    latest: HashMap<ObjId, (u64, WorkerId)>,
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
            let &(version, holder) = self
                .latest
                .get(&object)
                .ok_or(Error::UnknownObject(object))?;
            dependencies.push(Dependency {
                input: ObjectVersion { object, version },
                output: ObjectVersion {
                    object,
                    version: version + 1,
                },
                source: (holder != worker).then_some(holder),
            });
        }
        let plan = Arc::new(TaskPlan {
            invocation: self.next_task,
            worker,
            dependencies,
        });
        for dep in &plan.dependencies {
            let latest = (dep.output.version, worker);
            self.latest.insert(dep.input.object, latest);
        }
        self.next_task += 1;
        Ok(AssignedTask { plan, task })
    }
}
