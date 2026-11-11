//! Shared task contracts and value refinement, without either runtime module.
#[path = "../../framework/mod.rs"]
pub mod framework;

use framework::commit::{commit_effects, permits_match_invariants};
use framework::permissions::{ObjInvariant, Permit, PermitList};
use framework::proof::task::lemma_task_value_refinement;
use framework::spec::task::*;
use framework::store::{holds, holds_all, CommitStore, ReadWrite, StoreHandle, StoreWitness};
use framework::types::{ObjId, TaskId};
use std::sync::Arc;
use vstd::prelude::*;

verus! {

pub open spec fn copied_value(value: Option<u64>) -> u64 {
    match value {
        Some(value) => value,
        None => 0,
    }
}

/// Copy `source` to `destination` and return the value; an absent source copies 0.
pub struct CopyTask {
    pub source: ObjId,
    pub destination: ObjId,
}

impl Task<u64> for CopyTask {
    type Output = u64;

    open spec fn semantics(&self, state: IMap<ObjId, u64>) -> TaskOutput<u64, u64> {
        let value = copied_value(state.get(self.source));
        TaskOutput { result: value, writes: seq![(self.destination, value)] }
    }

    fn run<View: TaskView<u64>>(&self, view: &mut View) -> (out: (u64, Vec<(ObjId, u64)>)) {
        // The contract must bind the body to its stated semantics.
        #[cfg(reject_wrong_body_task)]
        return copy(view.get(self.source), self.source);
        copy(view.get(self.source), self.destination)
    }
}

/// The computation depends only on the value supplied by the read operation.
fn copy(value: Option<u64>, destination: ObjId) -> (output: (u64, Vec<(ObjId, u64)>))
    ensures
        output.0 == copied_value(value),
        output.1@ == seq![(destination, output.0)],
{
    let result = match value {
        Some(value) => value,
        None => 0,
    };
    let mut writes = Vec::new();
    writes.push((destination, result));
    (result, writes)
}

/// The read ties the input to storage; commit and release tie the writes to the evidence a worker holds.
/// Input agreement with earlier tasks is a separate runtime obligation.
pub fn copy_and_commit<S: CommitStore<Value = u64>>(
    store: &StoreHandle<S, ReadWrite>,
    task_id: TaskId,
    task: CopyTask,
    source_permit: Tracked<&Permit>,
    invariants: Tracked<&Seq<Arc<ObjInvariant>>>,
    permits: PermitList,
) -> (out: (u64, Tracked<StoreWitness<u64>>, Ghost<TaskExecution<u64, u64>>))
    requires
        source_permit@.wf(),
        source_permit@.obj == task.source,
        holds(store.id(), (task.source, source_permit@.version()), source_permit@.auth_id),
        holds_all(store.id(), permits.view()),
        permits.wf(),
        permits.objs().contains(task.destination),
        permits.no_overflow(),
        permits_match_invariants(*invariants@, permits),
    ensures
        out.2@.output == task.semantics(out.2@.inputs),
        reads_determine_output(|state| task.semantics(state), out.2@.inputs, out.2@.reads),
        out.2@.reads == ISet::empty().insert(task.source),
        out.2@.inputs.get(task.source) == store.value_at(
            source_permit@.auth_id,
            task.source,
            source_permit@.version(),
        ),
        out.2@.output.result == out.0,
        out.2@.output.writes == out.1@.writes(),
        out.1@.matches(store.id(), task_id, out.2@.output.writes),
        out.1@.store_map().get(task.destination) == Some(out.0),
{
    let value = store.read_held(&task.source, source_permit);
    let ghost inputs = match value {
        Some(value) => IMap::empty().insert(task.source, value),
        None => IMap::empty(),
    };
    let (result, writes) = copy(value, task.destination);
    let ghost execution = TaskExecution {
        inputs,
        reads: ISet::empty().insert(task.source),
        output: TaskOutput { result, writes: writes@ },
    };
    let committed = commit_effects(store, task_id, &writes, invariants, permits);
    // Application evidence must name the store it was applied to.
    #[cfg(reject_foreign_store)]
    assert(committed.matches(store.id() + 1, task_id, writes@));
    let (_, witness) = committed.release(Ghost(store.id()), Ghost(task_id), Ghost(writes@));
    proof {
        assert(writes@[0] == (task.destination, result));
    }
    (result, witness, Ghost(execution))
}

/// Two dependent tasks use the same theorem, including absent sources and aliased objects.
proof fn copy_chain(initial: IMap<ObjId, u64>, source: ObjId, middle: ObjId, destination: ObjId) {
    reveal_with_fuel(values_after, 3);
    reveal_with_fuel(apply_writes, 2);
    let first = CopyTask { source, destination: middle };
    let second = CopyTask { source: middle, destination };
    let value = copied_value(initial.get(source));
    // Only the observed object matters; other input-map entries need not match the prefix.
    let second_inputs = IMap::empty().insert(middle, value);
    let executions = seq![
        TaskExecution { inputs: initial, reads: iset![source], output: first.semantics(initial) },
        TaskExecution {
            inputs: second_inputs,
            reads: iset![middle],
            output: second.semantics(second_inputs),
        },
    ];
    lemma_task_value_refinement(initial, task_semantics(seq![first, second]), executions);
    assert(execution_outputs(executions) == seq![
        TaskOutput { result: value, writes: seq![(middle, value)] },
        TaskOutput { result: value, writes: seq![(destination, value)] },
    ]);
    assert(values_after(initial, execution_outputs(executions)) == initial.insert(
        middle,
        value,
    ).insert(destination, value));
}

/// Empty batches retain their results, and duplicate writes keep their order.
proof fn duplicate_and_empty(initial: IMap<ObjId, u64>, object: ObjId) {
    let write = |values: IMap<ObjId, u64>|
        TaskOutput { result: 7u64, writes: seq![(object, 1u64), (object, 2u64)] };
    let empty = |values: IMap<ObjId, u64>|
        TaskOutput { result: 9u64, writes: Seq::<(ObjId, u64)>::empty() };
    let executions = seq![
        TaskExecution { inputs: IMap::empty(), reads: ISet::empty(), output: write(IMap::empty()) },
        TaskExecution { inputs: IMap::empty(), reads: ISet::empty(), output: empty(IMap::empty()) },
    ];
    lemma_task_value_refinement(initial, seq![write, empty], executions);
    reveal_with_fuel(values_after, 3);
    reveal_with_fuel(apply_writes, 3);
    assert(values_after(initial, execution_outputs(executions)) == initial.insert(object, 2u64));
    assert(execution_outputs(executions)[1].result == 9);
    lemma_task_value_refinement(initial, Seq::<TaskSemantics<u64, u64>>::empty(), Seq::empty());
    assert(values_after(initial, Seq::<TaskOutput<u64, u64>>::empty()) == initial);
}

pub open spec fn branch_source(
    state: IMap<ObjId, u64>,
    flag: ObjId,
    left: ObjId,
    right: ObjId,
) -> ObjId {
    if state.get(flag) == Some(0) {
        left
    } else {
        right
    }
}

/// A task's read set can depend on its input; unused branches need no matching values.
proof fn branch_reads(
    initial: IMap<ObjId, u64>,
    inputs: IMap<ObjId, u64>,
    flag: ObjId,
    left: ObjId,
    right: ObjId,
    destination: ObjId,
)
    requires
        values_agree_on(inputs, initial, iset![flag, branch_source(inputs, flag, left, right)]),
{
    let task = |state|
        CopyTask { source: branch_source(state, flag, left, right), destination }.semantics(state);
    let source = branch_source(inputs, flag, left, right);
    let reads = iset![flag, source];
    assert forall|other: IMap<ObjId, u64>| #[trigger]
        values_agree_on(inputs, other, reads) implies task(inputs) == task(other) by {
        assert(reads.contains(flag) && reads.contains(source));
    }
    let executions = seq![TaskExecution { inputs, reads, output: task(inputs) }];
    lemma_task_value_refinement(initial, seq![task], executions);
    assert(execution_outputs(executions)[0] == task(initial));
}

} // verus!
