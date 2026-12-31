use crate::task::{Dependency, TaskPlan};
use crate::{Error, ObjId, ObjectVersion, Version, INITIAL_VERSION};
use rustc_hash::FxHashMap as HashMap;

/// Assigns each task, in log order, its position and its versions. Both backends use it; it
/// shares no state with the workers.
#[derive(Default)]
pub(crate) struct Planner {
    next_task: u64,
    /// How many plans were sent.
    sent: u64,
    /// Each accessed object's latest version.
    latest: HashMap<ObjId, Version>,
}

impl Planner {
    /// The plan names worker 0 and no sources, which is complete for one worker. Validation
    /// precedes mutation: a rejected task leaves the planner unchanged.
    pub(crate) fn assign_versions(&mut self, accesses: &[ObjId]) -> Result<TaskPlan, Error> {
        let mut dependencies: Vec<Dependency> = Vec::new();
        for &object in accesses {
            if dependencies.iter().any(|dep| dep.input.object == object) {
                return Err(Error::DuplicateObject(object));
            }
            dependencies.push(self.next_access(object));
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

    /// The object's latest version as the input, and the one after it as the output.
    fn next_access(&self, object: ObjId) -> Dependency {
        let version = self.latest.get(&object).map_or(INITIAL_VERSION, |v| *v);
        let at = |version: Version| ObjectVersion { object, version };
        Dependency {
            input: at(version),
            output: at(version + 1),
            source: None,
        }
    }

    /// Plans are sent in log order: `plan` must be the earliest one not sent yet.
    pub(crate) fn send(&mut self, plan: &TaskPlan) {
        assert_eq!(plan.invocation, self.sent, "tasks are sent in log order");
        self.sent += 1;
    }
}
