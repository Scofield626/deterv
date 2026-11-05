//! Final-state theorems for one optimistic epoch.
//!
//! `run_epoch` returns committed-execution evidence as `EpochOutput::completed`.
//! `EpochOutput::lemma_history_sequential` states its history is sequential, for any callbacks.
//! `EpochOutput::lemma_serial_results` adds `deterministic_optimistic_task` and derives the
//! premises of the shared `lemma_task_value_refinement`.
use super::speculation::{
    deterministic_optimistic_task, invoked_as, read_set, Execution, ReadView,
};
use super::EpochOutput;
use crate::framework::proof::history::lemma_replay_values_after;
use crate::framework::proof::task::lemma_task_value_refinement;
use crate::framework::spec::history::{replay, sequential};
use crate::framework::spec::task::{
    execution_outputs, reads_determine_output, sequential_outputs, values_after, values_agree_on,
    TaskExecution, TaskOutput, TaskSemantics,
};
use crate::framework::store::OptimisticCommitStore;
use crate::framework::types::*;
use vstd::prelude::*;

verus! {

impl<S: OptimisticCommitStore, R, F> EpochOutput<S, R, F> where
    F: Fn(&mut ReadView<S>) -> (R, Vec<(ObjId, S::Value)>),
 {
    /// For any callbacks, history entry `j` is an invocation of `tasks[j]` that returned result `j`.
    /// The history is sequential, and storage holds its replay.
    pub proof fn lemma_history_sequential(&self, tasks: Seq<F>, initial: IMap<ObjId, S::Value>)
        requires
            self.completed(tasks, initial),
        ensures
            sequential(initial, self.history()),
            self.history().len() == tasks.len(),
            forall|j: int|
                0 <= j < tasks.len() ==> invoked_as::<S, F, R>(
                    tasks[j],
                    #[trigger] self.history()[j],
                    self.result_values()[j],
                ),
            self.storage_values() == replay(initial, self.history(), tasks.len() as int),
    {
        assert forall|j: int| 0 <= j < tasks.len() implies invoked_as::<S, F, R>(
            tasks[j],
            #[trigger] self.history()[j],
            self.result_values()[j],
        ) by {
            self.committed@[j].lemma_invoked_as::<S>();
        }
    }

    /// For callbacks that follow `semantics`, results and storage values equal the sequential outputs.
    pub proof fn lemma_serial_results(
        &self,
        tasks: Seq<F>,
        initial: IMap<ObjId, S::Value>,
        semantics: Seq<TaskSemantics<S::Value, R>>,
    )
        requires
            self.completed(tasks, initial),
            semantics.len() == tasks.len(),
            forall|j: int|
                0 <= j < tasks.len() ==> #[trigger] deterministic_optimistic_task::<S, F, R>(
                    tasks[j],
                    semantics[j],
                ),
        ensures
            ({
                let outputs = sequential_outputs(initial, semantics);
                &&& self.result_values() == outputs.map_values(
                    |o: TaskOutput<S::Value, R>| o.result,
                )
                &&& self.storage_values() == values_after(initial, outputs)
            }),
    {
        self.lemma_history_sequential(tasks, initial);
        let (committed, history) = (self.committed@, self.history());
        let records = committed.map_values(
            |e: Execution<F, S::Value, R>|
                TaskExecution {
                    inputs: e.input_state(),
                    reads: read_set(e.reads()),
                    output: TaskOutput { result: e.result(), writes: e.writes() },
                },
        );
        // Determinism gives each output; the sequential history gives input agreement.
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
            committed[i].lemma_matches_semantics::<S>(semantics[i]);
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
