//! Shared task contracts and value refinement, without either runtime module.
#[path = "../../framework/mod.rs"]
pub mod framework;

use framework::permissions::PermitList;
use framework::refinement::lemma_task_value_refinement;
use framework::spec::task::*;
use framework::store::{CommitStore, ReadWrite, StoreHandle, StoreWitness};
use framework::types::{ObjId, TaskId};
use vstd::prelude::*;

verus! {

pub open spec fn copied_value(value: Option<u64>) -> u64 {
    match value {
        Some(value) => value,
        None => 0,
    }
}

pub open spec fn copy_spec(
    inputs: IMap<ObjId, u64>,
    source: ObjId,
    destination: ObjId,
) -> TaskOutput<u64, u64> {
    let value = copied_value(inputs.get(source));
    (value, seq![(destination, value)])
}

proof fn lemma_copy_reads(inputs: IMap<ObjId, u64>, source: ObjId, destination: ObjId)
    ensures
        reads_determine_output(
            |values| copy_spec(values, source, destination),
            inputs,
            iset![source],
        ),
{
    assert forall|other: IMap<ObjId, u64>| #[trigger]
        agrees_on(inputs, other, iset![source]) implies copy_spec(inputs, source, destination)
        == copy_spec(other, source, destination) by {
        assert(iset![source].contains(source));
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

/// The existing store boundary ties the specified writes to actual application.
/// Input agreement with earlier tasks is a separate runtime obligation.
pub fn copy_and_apply<S: CommitStore<Value = u64>>(
    store: &StoreHandle<S, ReadWrite>,
    task_id: TaskId,
    source: ObjId,
    destination: ObjId,
    permits: Tracked<&PermitList>,
) -> (out: (u64, Tracked<StoreWitness<u64>>, Ghost<TaskExecution<u64, u64>>))
    requires
        permits@.wf(),
        permits@.objs().contains(source),
        permits@.objs().contains(destination),
    ensures
        out.2@.output == copy_spec(out.2@.inputs, source, destination),
        reads_determine_output(
            |values| copy_spec(values, source, destination),
            out.2@.inputs,
            out.2@.reads,
        ),
        out.2@.reads == ISet::empty().insert(source),
        out.2@.output == (out.0, out.1@.writes()),
        out.1@.matches(store.id(), task_id, out.2@.output.1),
        out.1@.store_map().get(destination) == Some(out.0),
{
    let value = store.read(&source);
    let ghost inputs = match value {
        Some(value) => IMap::empty().insert(source, value),
        None => IMap::empty(),
    };
    let (result, writes) = copy(value, destination);
    let ghost execution = TaskExecution {
        inputs,
        reads: ISet::empty().insert(source),
        output: (result, writes@),
    };
    let witness = store.apply(task_id, &writes, permits);
    proof {
        lemma_copy_reads(inputs, source, destination);
        assert(writes@[0] == (destination, result));
    }
    (result, witness, Ghost(execution))
}

/// Two dependent tasks use the same theorem, including absent sources and aliased objects.
proof fn copy_chain(initial: IMap<ObjId, u64>, source: ObjId, middle: ObjId, destination: ObjId) {
    reveal_with_fuel(apply_outputs, 3);
    reveal_with_fuel(framework::store::apply_writes, 2);
    let first = |values| copy_spec(values, source, middle);
    let second = |values| copy_spec(values, middle, destination);
    let value = copied_value(initial.get(source));
    // Only the observed object matters; other input-map entries need not match the prefix.
    let second_inputs = IMap::empty().insert(middle, value);
    let executions = seq![
        TaskExecution { inputs: initial, reads: iset![source], output: first(initial) },
        TaskExecution {
            inputs: second_inputs,
            reads: iset![middle],
            output: second(second_inputs),
        },
    ];
    lemma_copy_reads(initial, source, middle);
    lemma_copy_reads(second_inputs, middle, destination);
    lemma_task_value_refinement(initial, seq![first, second], executions);
    assert(execution_outputs(executions) == seq![
        (value, seq![(middle, value)]),
        (value, seq![(destination, value)]),
    ]);
    assert(apply_outputs(initial, execution_outputs(executions)) == initial.insert(
        middle,
        value,
    ).insert(destination, value));
}

/// Empty batches retain their results, and duplicate writes keep their order.
proof fn duplicate_and_empty(initial: IMap<ObjId, u64>, object: ObjId) {
    let write = |values: IMap<ObjId, u64>| (7u64, seq![(object, 1u64), (object, 2u64)]);
    let empty = |values: IMap<ObjId, u64>| (9u64, Seq::<(ObjId, u64)>::empty());
    let executions = seq![
        TaskExecution { inputs: IMap::empty(), reads: ISet::empty(), output: write(IMap::empty()) },
        TaskExecution { inputs: IMap::empty(), reads: ISet::empty(), output: empty(IMap::empty()) },
    ];
    lemma_task_value_refinement(initial, seq![write, empty], executions);
    reveal_with_fuel(apply_outputs, 3);
    reveal_with_fuel(framework::store::apply_writes, 3);
    assert(apply_outputs(initial, execution_outputs(executions)) == initial.insert(object, 2u64));
    assert(execution_outputs(executions)[1].0 == 9);
    lemma_task_value_refinement(initial, Seq::<TaskSemantics<u64, u64>>::empty(), Seq::empty());
    assert(apply_outputs(initial, Seq::<TaskOutput<u64, u64>>::empty()) == initial);
}

/// A task's read set can depend on its input; unused branches need no matching values.
proof fn branch_reads(
    inputs: IMap<ObjId, u64>,
    flag: ObjId,
    left: ObjId,
    right: ObjId,
    destination: ObjId,
) {
    let task = |values: IMap<ObjId, u64>|
        copy_spec(
            values,
            if values.get(flag) == Some(0) {
                left
            } else {
                right
            },
            destination,
        );
    let source = if inputs.get(flag) == Some(0) {
        left
    } else {
        right
    };
    let reads = iset![flag, source];
    assert forall|other: IMap<ObjId, u64>| #[trigger] agrees_on(inputs, other, reads) implies task(
        inputs,
    ) == task(other) by {
        assert(reads.contains(flag) && reads.contains(source));
    }
    assert(reads_determine_output(task, inputs, reads));
}

} // verus!
