#[path = "../../framework/mod.rs"]
pub mod framework;

use framework::proof::sequential::{lemma_last_accessor, lemma_seq_exec_version_is_access_count};
use framework::spec::sequential::*;
use framework::types::*;
use vstd::prelude::*;

verus! {

/// Disjoint and empty-footprint tasks do not replace an object's last accessor.
pub proof fn predecessor_across_unrelated_tasks() {
    let x = ObjId { id: 1 };
    let y = ObjId { id: 2 };
    let log = seq![
        Transaction { task_id: 0, access_set: ISet::empty().insert(x) },
        Transaction { task_id: 1, access_set: ISet::empty().insert(y) },
        Transaction { task_id: 2, access_set: ISet::empty().insert(x) },
        Transaction { task_id: 3, access_set: ISet::empty() },
    ];
    reveal_with_fuel(last_accessor, 5);
    reveal_with_fuel(access_count, 5);
    lemma_last_accessor(log, x);
    lemma_seq_exec_version_is_access_count(log, x);
    assert(last_accessor(log, x) == Some(2int));
    assert(sequential_execution(log).get_version(x).value == INITIAL_VERSION + 2);
    assert(access_count(log.take(2), x) == 1);
    lemma_last_accessor(log.take(1), y);
    assert(last_accessor(log.take(1), y) is None);

    #[cfg(reject_stale_predecessor)]
    assert(last_accessor(log, x) == Some(0int));
    #[cfg(reject_stale_version)]
    assert(sequential_execution(log).get_version(x).value == INITIAL_VERSION + 1);
}

} // verus!
