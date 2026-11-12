use crate::{AssignedTask, DeterTask, Error, ObjId, ObjectVersion, WorkerId, INITIAL_VERSION};
use std::collections::HashMap;
use std::sync::{
    atomic::{AtomicU64, Ordering},
    Arc, Mutex,
};

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct InvocationId {
    pub run: u64,
    pub sequence: u64,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Dependency {
    pub input: ObjectVersion,
    pub output: ObjectVersion,
}

/// For each input whose consumer runs on another worker: the worker that produces it, or
/// that holds the initial version. The planner adds entries; the consumer's `wait` takes them.
pub(crate) type Sources = Arc<Mutex<HashMap<ObjectVersion, WorkerId>>>;

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TaskPlan {
    pub invocation: InvocationId,
    pub worker: WorkerId,
    pub dependencies: Vec<Dependency>,
}

impl TaskPlan {
    pub(crate) fn declares(&self, object: ObjId) -> bool {
        self.dependencies.iter().any(|d| d.input.object == object)
    }
}

/// Owned by the sequential dispatcher/coordinator. Workers only take entries from `sources`.
pub struct Planner {
    pub(crate) run: u64,
    workers: usize,
    next_task: u64,
    latest: HashMap<ObjId, (u64, WorkerId)>,
    pub(crate) sources: Sources,
}

impl Planner {
    pub(crate) fn new(workers: usize, owners: &[(ObjId, WorkerId)]) -> Result<Self, Error> {
        static NEXT_RUN: AtomicU64 = AtomicU64::new(0);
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
            run: NEXT_RUN.fetch_add(1, Ordering::Relaxed),
            workers,
            next_task: 0,
            latest,
            sources: Sources::default(),
        })
    }

    /// Validation precedes mutation: rejected registration leaves the planner unchanged.
    pub(crate) fn register<T: DeterTask>(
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
            invocation: InvocationId {
                run: self.run,
                sequence: self.next_task,
            },
            worker,
            dependencies,
        });
        let mut sources = self.sources.lock().unwrap();
        for dep in &plan.dependencies {
            let latest = (dep.output.version, worker);
            let previous = self.latest.insert(dep.input.object, latest);
            if let Some((_, source)) = previous.filter(|p| p.1 != worker) {
                sources.insert(dep.input, source);
            }
        }
        drop(sources);
        self.next_task += 1;
        Ok(AssignedTask { plan, task })
    }
}
