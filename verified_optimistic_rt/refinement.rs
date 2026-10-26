//! Final-state theorem for one optimistic epoch.
//!
//! `run_epoch` returns committed-execution evidence as `EpochOutput::completed`.
//! `EpochOutput::lemma_serial_results` turns that evidence into the premises of the shared
//! `lemma_task_value_refinement`, for callbacks that satisfy `deterministic_optimistic_task`.
use super::speculation::{deterministic_optimistic_task, Execution, ReadView};
use super::{committed_executions, committed_outputs, EpochOutput};
use crate::framework::spec::sequential::Transaction;
use crate::framework::spec::task::{
    execution_outputs, lemma_task_value_refinement, reads_determine_output, sequential_outputs,
    values_after, values_agree_on, TaskExecution, TaskOutput, TaskSemantics,
};
use crate::framework::store::{write_data_objs, OptimisticCommitStore};
use crate::framework::types::*;
use vstd::prelude::*;

verus! {

broadcast use {vstd::seq::group_seq_lemmas, vstd::seq_lib::group_seq_properties};

/// Deterministic callbacks' committed executions produce the sequential specification's outputs.
proof fn lemma_sequential_outputs<
    S: OptimisticCommitStore,
    F: Fn(&mut ReadView<S>) -> (R, Vec<(ObjId, S::Value)>),
    R,
>(
    committed: Seq<Execution<F, S::Value, R>>,
    tasks: Seq<F>,
    results: Seq<R>,
    log: Seq<Transaction>,
    initial: IMap<ObjId, S::Value>,
    semantics: Seq<TaskSemantics<S::Value, R>>,
)
    requires
        committed_executions::<S, F, R>(committed, tasks, results, log, initial),
        committed.len() == tasks.len() == semantics.len(),
        forall|j: int|
            0 <= j < tasks.len() ==> #[trigger] deterministic_optimistic_task::<S, F, R>(
                tasks[j],
                semantics[j],
            ),
    ensures
        committed_outputs(committed) == sequential_outputs(initial, semantics),
{
    // Record each committed execution for the shared theorem.
    let records = committed.map_values(
        |e: Execution<F, S::Value, R>|
            TaskExecution {
                inputs: e.input_state(),
                reads: write_data_objs(e.reads()),
                output: TaskOutput { result: e.result(), writes: e.writes() },
            },
    );
    assert forall|i: int| 0 <= i < records.len() implies {
        &&& #[trigger] records[i].output == semantics[i](records[i].inputs)
        &&& reads_determine_output(semantics[i], records[i].inputs, records[i].reads)
        &&& values_agree_on(
            records[i].inputs,
            values_after(initial, execution_outputs(records.take(i))),
            records[i].reads,
        )
    } by {
        committed[i].lemma_matches_semantics::<S>(semantics[i]);
        assert(execution_outputs(records.take(i)) =~= committed_outputs(committed.take(i)));
    }
    lemma_task_value_refinement(initial, semantics, records);
}

impl<S: OptimisticCommitStore, R, F> EpochOutput<S, R, F> where
    F: Fn(&mut ReadView<S>) -> (R, Vec<(ObjId, S::Value)>),
 {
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
        let committed = self.committed@;
        lemma_sequential_outputs(committed, tasks, self.results@, self.log@, initial, semantics);
    }
}

} // verus!
