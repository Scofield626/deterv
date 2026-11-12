use crate::task::{Assigned, Dependency, Sent, TaskPlan, TaskPlanStaged};
use crate::{Error, ObjId, ObjectVersion, INITIAL_VERSION};
use std::collections::HashMap;

/// Assigns each task, in log order, its position and its versions. Both backends use it; it
/// shares no state with the workers.
#[derive(Default)]
pub(crate) struct Planner {
    next_task: u64,
    /// How many plans were sent.
    sent: u64,
    /// Each accessed object's latest version.
    latest: HashMap<ObjId, u64>,
}

impl Planner {
    /// The plan names worker 0 and no sources, which is complete for one worker. Validation
    /// precedes mutation: a rejected task leaves the planner unchanged.
    pub(crate) fn assign_versions(&mut self, accesses: &[ObjId]) -> Result<TaskPlan, Error> {
        let mut dependencies: Vec<Dependency> = Vec::new();
        for &object in accesses {
            if dependencies.iter().any(|d| d.input.object == object) {
                return Err(Error::DuplicateObject(object));
            }
            let version = self.latest.get(&object).map_or(INITIAL_VERSION, |v| *v);
            dependencies.push(Dependency {
                input: ObjectVersion { object, version },
                output: ObjectVersion {
                    object,
                    version: version + 1,
                },
                source: None,
            });
        }
        for dep in &dependencies {
            self.latest.insert(dep.input.object, dep.output.version);
        }
        let plan = TaskPlan {
            invocation: self.next_task,
            worker: 0,
            dependencies,
        };
        self.next_task += 1;
        Ok(plan)
    }

    /// Plans are sent in log order: `plan` must be the earliest one not sent yet.
    pub(crate) fn send(&mut self, plan: TaskPlanStaged<Assigned>) -> TaskPlanStaged<Sent> {
        assert_eq!(plan.invocation, self.sent, "tasks are sent in log order");
        self.sent += 1;
        plan.next()
    }
}
