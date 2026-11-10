#[path = "../../distributed/facts/mod.rs"]
pub mod fetch_facts;
#[path = "../../framework/mod.rs"]
pub mod framework;

use fetch_facts::{boundaries::*, spec::*};
use framework::types::ObjId;
use vstd::prelude::*;

verus! {

pub proof fn projection_keeps_live_objects_and_drops_absence() {
    let x = ObjId { id: 1 };
    let y = ObjId { id: 2 };
    let log: Log<nat, ()> = Log {
        initial: IMap::empty().insert(x, 5nat),
        transactions: Seq::empty(),
        tasks: Seq::empty(),
    };
    fetch_facts::proof::lemma_named_value(log, 0, x);
    fetch_facts::proof::lemma_named_value(log, 0, y);
    let copies = Map::empty().insert(x, Copy { version: 2, value: Some(5nat) }).insert(
        y,
        Copy { version: 2, value: None },
    );
    assert(store_inv(log, copies));
    lemma_final_state(log, copies);
    assert(projection(copies) == log.initial);
}

/// A concrete counterexample to monotonic storage in the unchanged handler.
/// Value-fact preservation must not be mistaken for exclusion of late writes.
pub proof fn late_import_can_roll_back_a_slot() {
    let o = ObjId { id: 1 };
    let store = Map::empty().insert(o, Copy { version: 5, value: Some(50nat) });
    let after = install(store, o, Copy { version: 3, value: Some(30nat) });
    assert(after[o].version == 3);
    #[cfg(reject_monotonic_import)]
    assert(after[o].version >= store[o].version);
}

pub proof fn final_projection_needs_coverage<V, R>(log: Log<V, R>, copies: Map<ObjId, Copy<V>>)
    requires
        log_wf(log),
        store_inv(log, copies),
        cfg!(reject_missing_final_object) || (forall|o: ObjId| #[trigger]
            state(log, log.tasks.len() as int).contains_key(o) ==> copies.contains_key(o)),
        forall|o: ObjId| #[trigger]
            copies.contains_key(o) ==> copies[o].version == version(log, log.tasks.len() as int, o),
{
    lemma_final_state(log, copies);
}

} // verus!
