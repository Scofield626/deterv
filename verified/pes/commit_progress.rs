//! Commit progress before joining workers. The registration order fixes
//! the dependency graph. Each worker walks its declared slots in reverse.
use super::runtime::Runtime;
use super::vdc::{lemma_declared_versions, lemma_producer, version_after};
use crate::framework::proof::liveness::theorem_liveness;
use crate::framework::proof::sequential::lemma_access_count_take;
use crate::framework::spec::liveness::*;
use crate::framework::spec::runtime::DeterministicRuntime;
use crate::framework::spec::sequential::access_count;
use crate::framework::spec::task::Task;
use crate::framework::store::CommitStore;
use crate::framework::types::*;
use vstd::prelude::*;

verus! {

/// The two vectors walked in reverse by run_registered_task and
/// publish_successor_cells. None denotes a directly supplied initial permit.
pub ghost struct Handoffs {
    pub inputs: Seq<Option<(ObjId, InstanceId)>>,
    pub outputs: Seq<InstanceId>,
}

/// First occurrences in one execution. acquired(i, k) means that the
/// worker has taken the suffix starting at k, leaving k permits to take.
pub ghost struct Run {
    pub commits: Commits,
    pub signaled: spec_fn(InstanceId) -> Event,
    pub woke: spec_fn(InstanceId) -> Event,
    pub acquired: spec_fn(int, nat) -> Event,
}

impl Run {
    /// Scheduling starts each worker. A signal is delivered even when
    /// publication precedes the consumer's arrival at the wait.
    pub open spec fn environment(self, job: Handoffs, i: int) -> bool {
        &&& (self.acquired)(i, job.inputs.len()) is Some
        &&& forall|k: int|
            0 <= k < job.inputs.len() ==> match #[trigger] job.inputs[k] {
                None => true,
                Some((_, id)) => (self.acquired)(i, (k + 1) as nat) is Some && (self.signaled)(
                    id,
                ) is Some ==> (self.woke)(id) is Some,
            }
    }

    /// Each finite segment runs to its next milestone when enabled.
    /// Acquisition and publication both walk the registered vectors backwards.
    pub open spec fn worker(self, job: Handoffs, i: int) -> bool {
        &&& forall|k: int|
            0 <= k < job.inputs.len() ==> {
                let waiting = (self.acquired)(i, (k + 1) as nat) is Some;
                let enabled = match #[trigger] job.inputs[k] {
                    None => true,
                    Some((_, id)) => (self.woke)(id) is Some,
                };
                waiting && enabled ==> (self.acquired)(i, k as nat) is Some
            }
        &&& (self.acquired)(i, 0) is Some ==> (self.commits)(i) is Some
        &&& forall|k: int|
            0 <= k < job.outputs.len() ==> {
                let previous = if k + 1 == job.outputs.len() {
                    (self.commits)(i)
                } else {
                    (self.signaled)(job.outputs[k + 1])
                };
                previous is Some ==> (self.signaled)(#[trigger] job.outputs[k]) is Some
            }
    }

    pub open spec fn admissible(self, jobs: Seq<Handoffs>) -> bool {
        forall|i: int|
            0 <= i < jobs.len() ==> self.environment(#[trigger] jobs[i], i) && self.worker(
                jobs[i],
                i,
            )
    }

    proof fn publish(self, job: Handoffs, i: int, k: int)
        requires
            self.worker(job, i),
            0 <= k < job.outputs.len(),
            (self.commits)(i) is Some,
        ensures
            (self.signaled)(job.outputs[k]) is Some,
        decreases job.outputs.len() - k,
    {
        if k + 1 < job.outputs.len() {
            self.publish(job, i, k + 1);
        }
    }
}

impl<S: CommitStore, T: Task<S::Value>> Runtime<S, T> {
    /// Project each worker's vector to the identities registered for its
    /// input and successor slots. Initial permits require no notification.
    pub open(super) spec fn handoffs(&self) -> Seq<Handoffs> {
        let cells = self.state().cells();
        Seq::new(
            self.handles.len() as nat,
            |i: int|
                {
                    let h = self.handles@[i];
                    Handoffs {
                        inputs: h.accesses().map_values(
                            |slot: ObjKey|
                                if slot.1.value == INITIAL_VERSION {
                                    None
                                } else {
                                    Some((slot.0, cells[slot]))
                                },
                        ),
                        outputs: h.accesses().map_values(
                            |slot: ObjKey| h.outputs()[(slot.0, slot.1.next_spec())],
                        ),
                    }
                },
        )
    }

    /// The last earlier accessor owns this exact cell, at the input
    /// version. Locate its position in that worker's publication loop.
    proof fn producer(&self, i: int, k: int, obj: ObjId, id: InstanceId) -> (out: (int, int))
        requires
            self.wf(),
            0 <= i < self.jobs().count,
            0 <= k < self.handoffs()[i].inputs.len(),
            self.handoffs()[i].inputs[k] == Some((obj, id)),
        ensures
            0 <= out.0 < i,
            (self.jobs().awaits)(i, out.0),
            0 <= out.1 < self.handoffs()[out.0].outputs.len(),
            self.handoffs()[out.0].outputs[out.1] == id,
    {
        let log = self.state().log();
        let h = self.handles@[i];
        h.lemma_input_versions(self.state(), i);
        lemma_declared_versions(h.accesses());
        let slot = h.accesses()[k];
        assert(slot == (obj, version_after(log, i, obj)));
        assert(access_count(log.take(i), obj) > 0);
        let j = lemma_producer(log, i, obj);
        assert((self.jobs().awaits)(i, j));
        let producer = self.handles@[j];
        producer.lemma_input_versions(self.state(), j);
        assert(producer.outputs().contains_key(slot));
        assert(self.state().cells().contains_key(slot));
        assert(producer.versions().contains_key(obj));
        let accesses = producer.accesses();
        let m = choose|m: int| 0 <= m < accesses.len() && #[trigger] accesses[m].0 == obj;
        assert(log.take(j + 1).drop_last() =~= log.take(j));
        lemma_access_count_take(log, j + 1, obj);
        lemma_declared_versions(accesses);
        assert(accesses[m].1.next_spec() == slot.1);
        (j, m)
    }

    /// Induct over the remaining inputs. Once the predecessors have
    /// committed, each wait can be discharged through a producer's signal.
    proof fn acquire_suffix(&self, run: Run, i: int, k: nat, s: nat)
        requires
            self.wf(),
            run.admissible(self.handoffs()),
            0 <= i < self.jobs().count,
            k <= self.handoffs()[i].inputs.len(),
            unblocked(self.jobs().awaits, run.commits, i, s),
        ensures
            (run.acquired)(i, k) is Some,
        decreases self.handoffs()[i].inputs.len() - k,
    {
        let jobs = self.handoffs();
        let job = jobs[i];
        if k < job.inputs.len() {
            self.acquire_suffix(run, i, k + 1, s);
            if let Some((obj, id)) = job.inputs[k as int] {
                let (j, m) = self.producer(i, k as int, obj, id);
                run.publish(jobs[j], j, m);
            }
        }
    }

    pub proof fn lemma_commits(&self, run: Run)
        requires
            self.wf(),
            run.admissible(self.handoffs()),
        ensures
            all_committed(self.tasks().len(), run.commits),
    {
        self.lemma_acyclic();
        let jobs = self.jobs();
        let commits = run.commits;
        assert forall|i: int, s: nat|
            0 <= i < jobs.count && #[trigger] unblocked(jobs.awaits, commits, i, s) implies commits(
            i,
        ) is Some by {
            self.acquire_suffix(run, i, 0, s);
            assert(run.worker(self.handoffs()[i], i));
        }
        theorem_liveness(jobs, commits);
    }
}

} // verus!
