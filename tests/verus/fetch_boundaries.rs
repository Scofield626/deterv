#[path = "../../distributed/facts/mod.rs"]
pub mod fetch_facts;
#[path = "../../framework/mod.rs"]
pub mod framework;

use fetch_facts::{boundaries::*, spec::*};
use framework::types::ObjId;
use vstd::prelude::*;

verus! {

pub proof fn reissued_reply_does_not_signal_twice<V, R>(log: Log<V, R>, o: ObjId, copy: Copy<V>)
    requires
        fact(log, o, copy),
{
    let local = Imports { store: Map::empty(), pending: Set::empty() };
    let first = receive(request(local, (o, copy.version)), o, copy);
    assert(first.1 == Some((o, copy.version)));
    let second = receive(request(first.0, (o, copy.version)), o, copy);
    assert(second.1.is_none());
    assert(second.0.store == first.0.store);
    #[cfg(reject_duplicate_signal)]
    assert(second.1.is_some());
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
