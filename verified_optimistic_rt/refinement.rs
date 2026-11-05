//! Final-state theorem for one optimistic epoch.
//!
//! `run_epoch` returns committed-execution evidence as `EpochOutput::completed`.
//! `EpochOutput::lemma_serial_results` turns that evidence into the premises of the shared
//! `lemma_task_value_refinement`, using each task's contract.
use super::spec::{committed_executions, committed_outputs, read_set};
use super::speculation::Execution;
use super::EpochOutput;
use crate::framework::proof::task::lemma_task_value_refinement;
use crate::framework::spec::task::{
    execution_outputs, reads_determine_output, sequential_outputs, task_semantics, values_after,
    values_agree_on, Task, TaskExecution, TaskOutput,
};
use crate::framework::store::OptimisticCommitStore;
use crate::framework::types::*;
use vstd::prelude::*;

verus! {

broadcast use {vstd::seq::group_seq_lemmas, vstd::seq_lib::group_seq_properties};

/// Committed executions produce the sequential outputs of their tasks' specifications.
proof fn lemma_sequential_outputs<S: OptimisticCommitStore, T: Task<S::Value, Output = R>, R>(
    committed: Seq<Execution<T, S::Value, R>>,
    tasks: Seq<T>,
    results: Seq<R>,
    initial: IMap<ObjId, S::Value>,
)
    requires
        committed_executions::<S, T, R>(committed, tasks, results, initial),
        committed.len() == tasks.len(),
    ensures
        committed_outputs(committed) == sequential_outputs(initial, task_semantics(tasks)),
{
    let semantics = task_semantics(tasks);
    // Record each committed execution for the shared theorem.
    let records = committed.map_values(
        |e: Execution<T, S::Value, R>|
            TaskExecution {
                inputs: e.input_state(),
                reads: read_set(e.reads()),
                output: TaskOutput { result: e.result(), writes: e.writes() },
            },
    );
    assert forall|i: int| 0 <= i < records.len() implies {
        let record = #[trigger] records[i];
        &&& record.output == semantics[i](record.inputs)
        &&& reads_determine_output(semantics[i], record.inputs, record.reads)
        &&& values_agree_on(
            record.inputs,
            values_after(initial, execution_outputs(records.take(i))),
            record.reads,
        )
    } by {
        committed[i].lemma_matches_semantics::<S>();
        assert(execution_outputs(records.take(i)) =~= committed_outputs(committed.take(i)));
    }
    lemma_task_value_refinement(initial, semantics, records);
}

impl<S: OptimisticCommitStore, R, T> EpochOutput<S, R, T> where
    T: Task<S::Value, Output = R>,
 {
    /// Results and storage values equal the sequential outputs of the tasks' specifications.
    pub proof fn lemma_serial_results(&self, tasks: Seq<T>, initial: IMap<ObjId, S::Value>)
        requires
            self.completed(tasks, initial),
        ensures
            ({
                let outputs = sequential_outputs(initial, task_semantics(tasks));
                &&& self.result_values() == outputs.map_values(
                    |o: TaskOutput<S::Value, R>| o.result,
                )
                &&& self.storage_values() == values_after(initial, outputs)
            }),
    {
        let committed = self.committed@;
        lemma_sequential_outputs::<S, T, R>(committed, tasks, self.results@, initial);
    }
}

} // verus!
