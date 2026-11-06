//! Final-state theorems for one optimistic epoch.
//!
//! `lemma_history_sequential` uses no task semantics.
//! `lemma_serial_results` adds each task's contract and applies `lemma_task_value_refinement`.
use super::spec::read_set;
use super::speculation::{invoked_as, Execution};
use super::EpochOutput;
use crate::framework::proof::history::lemma_replay_values_after;
use crate::framework::proof::task::lemma_task_value_refinement;
use crate::framework::spec::history::{replay, sequential};
use crate::framework::spec::task::{
    execution_outputs, reads_determine_output, sequential_outputs, task_semantics, values_after,
    values_agree_on, Task, TaskExecution, TaskOutput,
};
use crate::framework::store::OptimisticCommitStore;
use crate::framework::types::*;
use vstd::prelude::*;

verus! {

impl<S: OptimisticCommitStore, R, T> EpochOutput<S, R, T> where T: Task<S::Value, Output = R> {
    /// For any tasks, the history is sequential, entry `j` invoked `tasks[j]` and returned
    /// result `j`, and storage holds the replayed history.
    pub proof fn lemma_history_sequential(&self, tasks: Seq<T>, initial: IMap<ObjId, S::Value>)
        requires
            self.completed(tasks, initial),
        ensures
            sequential(initial, self.history()),
            self.history().len() == tasks.len(),
            forall|j: int|
                0 <= j < tasks.len() ==> invoked_as::<S, T, R>(
                    tasks[j],
                    #[trigger] self.history()[j],
                    self.result_values()[j],
                ),
            self.storage_values() == replay(initial, self.history(), tasks.len() as int),
    {
    }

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
        let (committed, history, semantics) = (
            self.committed@,
            self.history(),
            task_semantics(tasks),
        );
        let records = committed.map_values(
            |e: Execution<T, S::Value, R>|
                TaskExecution {
                    inputs: e.input_state(),
                    reads: read_set(e.reads()),
                    output: TaskOutput { result: e.result(), writes: e.writes() },
                },
        );
        // Each task's contract gives its output; the sequential history gives input agreement.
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
            lemma_replay_values_after(initial, history, execution_outputs(records.take(i)));
            let reads = committed[i].reads();
            assert forall|object: ObjId| #[trigger]
                read_set(reads).contains(object) implies committed[i].input_state().get(object)
                == replay(initial, history, i).get(object) by {
                let k = choose|k: int| 0 <= k < reads.len() && reads[k] == object;
                assert(history[i].reads[k] == (object, committed[i].input_state().get(object)));
            }
        }
        lemma_task_value_refinement(initial, semantics, records);
        lemma_replay_values_after(initial, history, execution_outputs(records));
    }
}

} // verus!
