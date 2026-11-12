use crate::task::{AssignedTask, Dependency, DeterTask, TaskPlan};
use crate::{Error, ObjId, ObjectVersion, WorkerId, INITIAL_VERSION};
use std::collections::HashMap;
use std::sync::Arc;

/// How the planner picks a task's worker.
#[derive(Clone, Copy, Debug)]
pub enum Placement {
    /// The worker that produced the most of the task's inputs; ties go round robin.
    MostInputs,
    RoundRobin,
}

/// Assigns each task, in log order, its versions and its worker. It shares no state with the
/// workers.
pub(crate) struct Planner {
    workers: usize,
    placement: Placement,
    next_task: u64,
    /// Each accessed object's latest version and the worker that produces it.
    latest: HashMap<ObjId, (u64, WorkerId)>,
}

impl Planner {
    pub(crate) fn new(workers: usize, placement: Placement) -> Self {
        Self {
            workers,
            placement,
            next_task: 0,
            latest: HashMap::new(),
        }
    }

    /// Validation precedes mutation: rejected registration leaves the planner unchanged.
    pub(crate) fn register<T: DeterTask>(&mut self, task: T) -> Result<AssignedTask<T>, Error> {
        let mut dependencies: Vec<Dependency> = Vec::new();
        let mut produced = vec![0; self.workers];
        for &object in task.accesses() {
            if dependencies.iter().any(|d| d.input.object == object) {
                return Err(Error::DuplicateObject(object));
            }
            let latest = self.latest.get(&object);
            let version = latest.map_or(INITIAL_VERSION, |latest| latest.0);
            let source = latest.map(|latest| latest.1);
            produced.iter_mut().zip(0..).for_each(|(count, worker)| {
                *count += usize::from(source == Some(worker));
            });
            dependencies.push(Dependency {
                input: ObjectVersion { object, version },
                output: ObjectVersion {
                    object,
                    version: version + 1,
                },
                source,
            });
        }
        let turn = self.next_task as usize;
        let worker = match self.placement {
            Placement::RoundRobin => turn % self.workers,
            Placement::MostInputs if dependencies.is_empty() => 0,
            Placement::MostInputs => {
                let most = produced.iter().max();
                let best: Vec<_> = (0..self.workers)
                    .filter(|&worker| Some(&produced[worker]) == most)
                    .collect();
                best[turn % best.len()]
            }
        };
        for dep in &mut dependencies {
            dep.source = dep.source.filter(|&source| source != worker);
            let latest = (dep.output.version, worker);
            self.latest.insert(dep.input.object, latest);
        }
        let plan = Arc::new(TaskPlan {
            invocation: self.next_task,
            worker,
            dependencies,
        });
        self.next_task += 1;
        Ok(AssignedTask { plan, task })
    }
}
