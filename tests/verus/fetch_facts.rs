#[path = "../../distributed/facts/mod.rs"]
pub mod fetch_facts;
#[path = "../../framework/mod.rs"]
pub mod framework;

use fetch_facts::{proof::*, spec::*};
use framework::{spec::task::*, types::ObjId};
use vstd::prelude::*;

verus! {

/// A nonempty, satisfiable log: a disjoint task preserves x's version and value.
pub proof fn named_value_across_disjoint_task() {
    use framework::spec::sequential::Transaction;
    let x = ObjId { id: 1 };
    let y = ObjId { id: 2 };
    let log = Log {
        initial: IMap::empty().insert(x, 10nat).insert(y, 20nat),
        transactions: seq![
            Transaction { task_id: 0, access_set: ISet::empty().insert(x) },
            Transaction { task_id: 1, access_set: ISet::empty().insert(y) },
        ],
        tasks: seq![
            (|_s: IMap<ObjId, nat>| TaskOutput { result: (), writes: seq![(x, 11nat)] }),
            (|_s: IMap<ObjId, nat>| TaskOutput { result: (), writes: seq![(y, 21nat)] }),
        ],
    };
    assert(log_wf(log));
    lemma_step(log, 0);
    lemma_step(log, 1);
    lemma_named_value(log, 0, x);
    lemma_named_value(log, 1, x);
    lemma_named_value(log, 2, x);
    assert(version(log, 0, x) == 2);
    assert(version(log, 1, x) == 3);
    assert(version(log, 2, x) == 3);
    assert(value(log, x, 2) == Some(10nat));
    assert(value(log, x, 3) == Some(11nat));
}

// Positive controls and unsound callers share the same contracts and call sites.
pub proof fn import_needs_a_fact<V, R>(
    log: Log<V, R>,
    store: Map<ObjId, Copy<V>>,
    o: ObjId,
    copy: Copy<V>,
)
    requires
        store_inv(log, store),
        cfg!(reject_unproven_reply) || fact(log, o, copy),
{
    lemma_import(log, store, o, copy);
}

pub proof fn input_needs_its_assigned_version<V, R>(
    log: Log<V, R>,
    i: int,
    copies: Map<ObjId, Copy<V>>,
    inputs: IMap<ObjId, V>,
)
    requires
        log_wf(log),
        0 <= i < log.tasks.len(),
        store_inv(log, copies),
        forall|o: ObjId| #[trigger]
            log.transactions[i].access_set.contains(o) ==> {
                &&& copies.contains_key(o)
                &&& (cfg!(reject_unchecked_version) || copies[o].version == version(log, i, o))
                &&& inputs.get(o) == copies[o].value
            },
{
    lemma_checked_inputs(log, i, copies, inputs);
}

pub proof fn an_unknown_version_is_not_a_fact<V, R>(log: Log<V, R>, o: ObjId, copy: Copy<V>)
    requires
        !known_version(log, o, copy.version),
        copy.value == value(log, o, copy.version),
{
    assert(!fact(log, o, copy));
    #[cfg(reject_unknown_version)]
    assert(fact(log, o, copy));
}

} // verus!
