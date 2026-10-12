//! A live read ticket prevents commit and retains the `log_prefix_len` recorded when execution starts.
#[path = "../../framework/mod.rs"]
pub mod framework;
#[path = "../../verified_optimistic_rt/phase.rs"]
mod phase;
use framework::permissions::{ObjInvariant, PermitList};
use framework::store::{CommitStore, ReadWrite, StoreHandle};
use phase::{commit_transaction, EpochPhase};
use std::sync::Arc;
use vstd::prelude::*;

verus! {

fn read_barrier<S: CommitStore>(store: &StoreHandle<S, ReadWrite>) {
    let tracked (instance, mut log_prefix_len, mut readers, tickets) = EpochPhase::Instance::new();
    let tracked ticket = instance.start(0, &log_prefix_len, &mut readers);
    #[cfg(reject_relabel_read)]
    assert(ticket.element().1 == 1);
    proof {
        #[cfg(not(reject_commit_during_read))]
        instance.finish(0, 0, &log_prefix_len, &mut readers, ticket);
    }
    let tracked invariants: Seq<Arc<ObjInvariant>> = Seq::tracked_empty();
    let permits = PermitList { len: 0, permits: Tracked(Seq::tracked_empty()) };
    let _ = commit_transaction(
        store,
        0,
        &Vec::new(),
        Tracked(&invariants),
        permits,
        Tracked(&instance),
        Tracked(&mut log_prefix_len),
        Tracked(&readers),
    );
    assert(log_prefix_len.value() == 1);
}

} // verus!
