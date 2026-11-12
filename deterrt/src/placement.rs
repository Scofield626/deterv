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
    pub(crate) workers: usize,
    pub(crate) policy: Placement,
    /// The worker that produced each accessed object's latest version.
    pub(crate) producers: HashMap<ObjId, WorkerId>,
}

impl Placer {
    pub(crate) fn place(&mut self, plan: &mut TaskPlan) {
        let mut produced = vec![0; self.workers];
        for dep in &mut plan.dependencies {
            dep.source = self.producers.get(&dep.input.object).copied();
            if let Some(source) = dep.source {
                produced[source] += 1;
            }
        }
        let turn = plan.invocation as usize;
        let worker = match self.policy {
            Placement::RoundRobin => turn % self.workers,
            Placement::MostInputs if plan.dependencies.is_empty() => 0,
            Placement::MostInputs => {
                let most = produced.iter().max();
                let best: Vec<_> = (0..self.workers)
                    .filter(|&worker| Some(&produced[worker]) == most)
                    .collect();
                best[turn % best.len()]
            }
        };
        plan.worker = worker;
        for dep in &mut plan.dependencies {
            dep.source = dep.source.filter(|&source| source != worker);
            self.producers.insert(dep.input.object, worker);
        }
    }
}
