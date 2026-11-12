use crate::task::TaskPlan;
use crate::{ObjId, WorkerId};
use std::collections::HashMap;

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
            producers: HashMap::new(),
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
                let mut produced = vec![0; self.workers];
                for source in plan.dependencies.iter().filter_map(|dep| dep.source) {
                    produced[source] += 1;
                }
                let most = produced.iter().max();
                let best: Vec<_> = (0..self.workers)
                    .filter(|&worker| Some(&produced[worker]) == most)
                    .collect();
                best[turn % best.len()]
            }
        }
    }
}
