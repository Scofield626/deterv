use crate::task::{Assigned, Dependency, Sent, TaskExecutionPlan, TaskPlan};
use crate::{Error, ObjId, ObjectVersion, WorkerId, INITIAL_VERSION};
use std::collections::HashMap;

/// How the planner picks a task's worker.
#[derive(Clone, Copy, Debug)]
pub enum Placement {
    /// The worker that produced the most of the task's inputs; ties go round robin. A task
    /// with no inputs goes to worker 0.
    MostInputs,
    RoundRobin,
}

/// Assigns each task, in log order, its versions and its worker. It shares no state with the
/// workers.
pub(crate) struct Planner {
    workers: usize,
    placement: Placement,
    next_task: u64,
    /// How many plans were sent.
    sent: u64,
    /// Each accessed object's latest version and the worker that produces it.
    latest: HashMap<ObjId, (u64, WorkerId)>,
}

impl Planner {
    pub(crate) fn new(workers: usize, placement: Placement) -> Self {
        Self {
            workers,
            placement,
            next_task: 0,
            sent: 0,
            latest: HashMap::new(),
        }
    }

    /// Validation precedes mutation: rejected registration leaves the planner unchanged.
    pub(crate) fn assign_versions(
        &mut self,
        accesses: &[ObjId],
    ) -> Result<TaskExecutionPlan<Assigned>, Error> {
        let mut dependencies: Vec<Dependency> = Vec::new();
        let mut produced = vec![0; self.workers];
        for &object in accesses {
            if dependencies.iter().any(|d| d.input.object == object) {
                return Err(Error::DuplicateObject(object));
            }
            let latest = self.latest.get(&object).copied();
            let version = latest.map_or(INITIAL_VERSION, |(version, _)| version);
            let source = latest.map(|(_, worker)| worker);
            if let Some(source) = source {
                produced[source] += 1;
            }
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
            self.latest
                .insert(dep.input.object, (dep.output.version, worker));
        }
        let plan = TaskPlan {
            invocation: self.next_task,
            worker,
            dependencies,
        };
        self.next_task += 1;
        Ok(TaskExecutionPlan::new(plan))
    }

    /// Plans are sent in log order: `plan` must be the earliest one not sent yet.
    pub(crate) fn send(&mut self, plan: TaskExecutionPlan<Assigned>) -> TaskExecutionPlan<Sent> {
        assert_eq!(plan.invocation, self.sent, "tasks are sent in log order");
        self.sent += 1;
        plan.next()
    }
}
