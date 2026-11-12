use crate::{AssignedTask, DeterTask, Error, ObjId, ObjectVersion, WorkerId, INITIAL_VERSION};
use std::collections::{HashMap, HashSet};
use std::sync::{
    atomic::{AtomicU64, Ordering},
    Arc,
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
    /// Where the predecessor will be produced, or where the initial version resides.
    pub source: WorkerId,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TaskPlan {
    pub invocation: InvocationId,
    pub worker: WorkerId,
    pub dependencies: Vec<Dependency>,
}

/// Owned by the sequential dispatcher/coordinator. No worker mutates it.
pub struct Planner {
    pub(crate) run: u64,
    workers: usize,
    next_task: u64,
    latest: HashMap<ObjId, (u64, WorkerId)>,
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
        let run = NEXT_RUN
            .fetch_update(Ordering::Relaxed, Ordering::Relaxed, |n| n.checked_add(1))
            .expect("runtime identity space exhausted");
        Ok(Self {
            run,
            workers,
            next_task: 0,
            latest,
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
        let next = self
            .next_task
            .checked_add(1)
            .ok_or(Error::TaskIdExhausted)?;
        let mut seen = HashSet::new();
        let mut dependencies = Vec::new();
        for &object in task.accesses() {
            if !seen.insert(object) {
                return Err(Error::DuplicateObject(object));
            }
            let &(version, source) = self
                .latest
                .get(&object)
                .ok_or(Error::UnknownObject(object))?;
            let successor = version
                .checked_add(1)
                .ok_or(Error::VersionExhausted(object))?;
            dependencies.push(Dependency {
                input: ObjectVersion { object, version },
                output: ObjectVersion {
                    object,
                    version: successor,
                },
                source,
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
        for dep in &plan.dependencies {
            self.latest
                .insert(dep.input.object, (dep.output.version, worker));
        }
        self.next_task = next;
        Ok(AssignedTask { plan, task })
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::TaskView;

    struct Read(Vec<ObjId>);
    impl DeterTask for Read {
        type Value = u64;
        type Output = ();
        fn accesses(&self) -> &[ObjId] {
            &self.0
        }
        fn execute(&self, _: &TaskView<'_, u64>) -> ((), Vec<(ObjId, u64)>) {
            ((), vec![])
        }
    }

    #[test]
    fn exhaustion_never_wraps_or_partially_updates_the_plan() {
        let mut p = Planner::new(1, &[(1, 0), (2, 0)]).unwrap();
        p.latest.insert(2, (u64::MAX, 0));
        assert!(matches!(
            p.register(Read(vec![1, 2]), 0),
            Err(Error::VersionExhausted(2))
        ));
        assert_eq!(p.latest[&1], (INITIAL_VERSION, 0));
        assert_eq!(p.next_task, 0);
        p.next_task = u64::MAX;
        assert!(matches!(
            p.register(Read(vec![]), 0),
            Err(Error::TaskIdExhausted)
        ));
        assert_eq!(p.next_task, u64::MAX);
    }
}
