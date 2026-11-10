//! Local import permits, network provenance, and the completed cluster's interpretation.
//! These model operations do not verify DashMap, TCP, or the runtime's task scheduler.
use super::{proof::*, spec::*};
use crate::framework::types::ObjId;
use vstd::prelude::*;

verus! {

pub type Slot = (ObjId, nat);

pub ghost struct Imports<V> {
    pub pending: Set<Slot>,
    pub store: Map<ObjId, Copy<V>>,
}

/// Issued locally before send. A new request may reissue a consumed slot; one-shot
/// means once per issuance, not once for the entire lifetime of an object/version.
pub open spec fn request<V>(local: Imports<V>, slot: Slot) -> Imports<V> {
    Imports { pending: local.pending.insert(slot), store: local.store }
}

/// Mirrors handle_stateful_reply for one object. Only a successful store advance
/// yields a signal; stale replies still consume their pending permit.
pub open spec fn receive<V>(local: Imports<V>, o: ObjId, copy: Copy<V>) -> (
    Imports<V>,
    Option<Slot>,
) {
    let slot = (o, copy.version);
    if !local.pending.contains(slot) {
        (local, None)
    } else {
        let advance = !local.store.contains_key(o) || local.store[o].version < copy.version;
        (
            Imports { pending: local.pending.remove(slot), store: install(local.store, o, copy) },
            if advance {
                Some(slot)
            } else {
                None
            },
        )
    }
}

/// One accepted delivery exhausts the permit. Without another request, every
/// duplicate stutters and cannot re-publish a signal.
pub proof fn lemma_receive_once<V, R>(log: Log<V, R>, local: Imports<V>, o: ObjId, copy: Copy<V>)
    requires
        store_inv(log, local.store),
        fact(log, o, copy),
    ensures
        store_inv(log, receive(local, o, copy).0.store),
        !receive(local, o, copy).0.pending.contains((o, copy.version)),
        receive(receive(local, o, copy).0, o, copy) == (receive(local, o, copy).0, None),
        receive(local, o, copy).1.is_some() ==> {
            &&& local.pending.contains((o, copy.version))
            &&& receive(local, o, copy).1 == Some((o, copy.version))
            &&& receive(local, o, copy).0.store[o] == copy
        },
{
    lemma_import(log, local.store, o, copy);
}

/// Facts in all previously sent packets. Retaining the history permits arbitrary
/// delay, loss, reorder, and duplication; it grants no receive without a send.
pub open spec fn sent_facts<V, R>(log: Log<V, R>, sent: Set<(ObjId, Copy<V>)>) -> bool {
    forall|packet: (ObjId, Copy<V>)| #[trigger]
        sent.contains(packet) ==> fact(log, packet.0, packet.1)
}

pub proof fn lemma_send<V, R>(log: Log<V, R>, sent: Set<(ObjId, Copy<V>)>, o: ObjId, copy: Copy<V>)
    requires
        sent_facts(log, sent),
        fact(log, o, copy),
    ensures
        sent_facts(log, sent.insert((o, copy))),
{
}

pub proof fn lemma_receive_from_wire<V, R>(
    log: Log<V, R>,
    sent: Set<(ObjId, Copy<V>)>,
    local: Imports<V>,
    o: ObjId,
    copy: Copy<V>,
)
    requires
        sent_facts(log, sent),
        sent.contains((o, copy)),
        store_inv(log, local.store),
    ensures
        store_inv(log, receive(local, o, copy).0.store),
{
    lemma_receive_once(log, local, o, copy);
}

/// Interpret one selected copy per object, dropping explicit absence values.
/// Callers select final-version copies across workers; stale replicas may remain.
pub open spec fn projection<V>(copies: Map<ObjId, Copy<V>>) -> IMap<ObjId, V> {
    IMap::new(
        |o: ObjId| copies.contains_key(o) && copies[o].value.is_some(),
        |o: ObjId| copies[o].value.unwrap(),
    )
}

/// Completion must supply every final live object and select its final version.
/// This is a state equality theorem, distinct from equality of completed results.
pub proof fn lemma_final_state<V, R>(log: Log<V, R>, copies: Map<ObjId, Copy<V>>)
    requires
        log_wf(log),
        store_inv(log, copies),
        forall|o: ObjId| #[trigger]
            state(log, log.tasks.len() as int).contains_key(o) ==> copies.contains_key(o),
        forall|o: ObjId| #[trigger]
            copies.contains_key(o) ==> copies[o].version == version(log, log.tasks.len() as int, o),
    ensures
        projection(copies) == state(log, log.tasks.len() as int),
{
    let final_state = state(log, log.tasks.len() as int);
    assert forall|o: ObjId| #[trigger] projection(copies).get(o) == final_state.get(o) by {
        if copies.contains_key(o) {
            lemma_named_value(log, log.tasks.len() as int, o);
        }
    }
    assert forall|o: ObjId| #[trigger]
        projection(copies).contains_key(o) == final_state.contains_key(o) by {
        assert(projection(copies).get(o) == final_state.get(o));
    }
    assert forall|o: ObjId| projection(copies).contains_key(o) implies #[trigger] projection(
        copies,
    )[o] == final_state[o] by {
        assert(projection(copies).get(o) == final_state.get(o));
    }
    assert(projection(copies) =~= final_state);
}

} // verus!
