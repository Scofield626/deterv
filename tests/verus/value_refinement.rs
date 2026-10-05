#[path = "../../framework/mod.rs"]
pub mod framework;

use framework::refinement::theorem_final_value_refinement;
use framework::spec::sequential::{last_accessor, Transaction};
use framework::spec::values::*;
use framework::types::*;
use vstd::prelude::*;

verus! {

spec fn evaluate(task: TaskId, reads: Map<ObjId, Option<int>>, obj: ObjId) -> Option<int> {
    if task == 0 {
        Some(1)
    } else if task == 1 && obj.id == 2 {
        Some(reads[ObjId { id: 1 }].unwrap() + 10)
    } else if task == 2 {
        Some(7)
    } else {
        reads[obj]
    }
}

spec fn inputs(task: int, obj: ObjId) -> Option<int> {
    if task == 1 && obj.id == 1 {
        Some(1)
    } else {
        None
    }
}

/// Cross-object computation, a read-only access, a disjoint task, and an empty task.
pub proof fn conditional_values() {
    let x = ObjId { id: 1 };
    let y = ObjId { id: 2 };
    let z = ObjId { id: 3 };
    let untouched = ObjId { id: 4 };
    let initial = Map::<ObjId, int>::empty().insert(untouched, 99);
    let log = seq![
        Transaction { task_id: 0, access_set: Set::empty().insert(x) },
        Transaction { task_id: 1, access_set: Set::empty().insert(x).insert(y) },
        Transaction { task_id: 2, access_set: Set::empty().insert(z) },
        Transaction { task_id: 3, access_set: Set::empty() },
    ];
    let eval = |task: TaskId, reads: Map<ObjId, Option<int>>, obj: ObjId|
        evaluate(task, reads, obj);
    let observed = |i: int, obj: ObjId| inputs(i, obj);
    reveal_with_fuel(last_accessor, 5);
    assert forall|i: int, obj: ObjId|
        #![trigger inputs(i, obj)]
        0 <= i < log.len() && log[i].access_set.contains(obj) implies inputs(i, obj)
        == match last_accessor(log.take(i), obj) {
        None => initial_value(initial, obj),
        Some(p) => evaluate(log[p].task_id, observed_inputs(log, observed, p), obj),
    } by {
        if i == 0 {
        } else if i == 1 {
        } else if i == 2 {
        } else {
        }
    }
    theorem_final_value_refinement(log, initial, eval, observed);
    assert(completed_value(log, initial, eval, observed, x) == Some(1int));
    assert(completed_value(log, initial, eval, observed, y) == Some(11int));
    assert(completed_value(log, initial, eval, observed, z) == Some(7int));
    assert(completed_value(log, initial, eval, observed, untouched) == Some(99int));
    assert(reference_value(log, initial, eval, y) == Some(11int));
    assert(reference_value(log, initial, eval, untouched) == Some(99int));

    #[cfg(reject_stale_value)]
    theorem_final_value_refinement(log, initial, eval, |i: int, obj: ObjId| None);
}

} // verus!
