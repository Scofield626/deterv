use crate::task::TaskPlan;
use crate::{ObjId, WorkerId};
use rustc_hash::FxHashMap as HashMap;

/// How a remote runtime picks a task's worker.
#[derive(Clone, Copy, Debug)]
pub enum Placement {
    /// The worker that produced the most of the task's inputs; ties go round robin. A task
    /// with no inputs goes to worker 0.
    MostInputs,
    RoundRobin,
}

/// For several workers: picks each task's worker and names the worker that produced each of
/// its inputs.
pub(crate) struct Placer {
    workers: usize,
    policy: Placement,
    /// The worker that produced each accessed object's latest version.
    producers: HashMap<ObjId, WorkerId>,
}

impl Placer {
    pub(crate) fn new(workers: usize, policy: Placement) -> Self {
        Self {
            workers,
            policy,
            producers: HashMap::default(),
        }
    }

    /// Set the plan's worker and each input's source, and record the worker as the producer
    /// of the plan's outputs.
    pub(crate) fn place(&mut self, plan: &mut TaskPlan) {
        for dep in &mut plan.dependencies {
            dep.source = self.producers.get(&dep.input.object).copied();
        }
        let worker = self.pick(plan);
        plan.worker = worker;
        for dep in &mut plan.dependencies {
            dep.source = dep.source.filter(|&source| source != worker);
            self.producers.insert(dep.input.object, worker);
        }
    }

    /// The plan's worker under the policy, given each input's producer in `source`.
    fn pick(&self, plan: &TaskPlan) -> WorkerId {
        let turn = plan.invocation as usize;
        match self.policy {
            Placement::RoundRobin => turn % self.workers,
            Placement::MostInputs if plan.dependencies.is_empty() => 0,
            Placement::MostInputs => {
                let deps = &plan.dependencies;
                let produced = |worker| deps.iter().filter(|d| d.source == Some(worker)).count();
                let most = (0..self.workers).map(produced).max().unwrap();
                let best = (0..self.workers).filter(|&worker| produced(worker) == most);
                best.clone().nth(turn % best.count()).unwrap()
            }
        }
    }
}
