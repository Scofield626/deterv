#![verifier::deprecated_postcondition_mut_ref_style(true)]
//! Read tickets prevent the coordinator from committing during speculative execution.
//! Each commit increases `log_prefix_len`, the number of committed transactions in the current epoch.
//!
//! Speculative execution reads shared store state directly, without a separate snapshot.
//! Recording `log_prefix_len` alone does not prove that the committed log stayed unchanged throughout those reads.
//! A commit between reads could otherwise mix values from two different log prefixes.
//!
//! One protocol instance covers an epoch, including initial speculation and retries.
//! Each speculative execution holds a read ticket until the coordinator joins it and retires the ticket.
//! `commit_transaction` requires zero active tickets before applying writes and increasing `log_prefix_len`.
//! The tickets are proof-only; worker joins provide the runtime ordering.
use crate::framework::commit::{commit_effects, permits_match_invariants, CommittedEffects};
use crate::framework::permissions::{ObjInvariant, PermitList};
use crate::framework::store::{write_data_objs, CommitStore, ReadWrite, StoreHandle};
use crate::framework::types::ObjId;
use std::sync::Arc;
use verus_state_machines_macros::tokenized_state_machine;
use vstd::multiset::Multiset;
use vstd::prelude::*;

tokenized_state_machine! { EpochPhase {
    fields {
        /// Number of transactions committed in this epoch.
        #[sharding(variable)]
        pub log_prefix_len: nat,
        #[sharding(variable)]
        pub readers: nat,
        /// Each ticket stores the transaction input position and `log_prefix_len` when execution starts.
        #[sharding(multiset)]
        pub tickets: Multiset<(nat, nat)>,
    }

    init! {
        new() {
            init log_prefix_len = 0;
            init readers = 0;
            init tickets = Multiset::empty();
        }
    }

    transition! {
        start(task: nat) {
            update readers = pre.readers + 1;
            add tickets += {(task, pre.log_prefix_len)};
        }
    }

    transition! {
        finish(task: nat, log_prefix_len: nat) {
            remove tickets -= {(task, log_prefix_len)};
            assert(pre.readers > 0);
            assert(log_prefix_len == pre.log_prefix_len);
            update readers = (pre.readers - 1) as nat;
        }
    }

    transition! {
        advance() {
            require pre.readers == 0;
            update log_prefix_len = pre.log_prefix_len + 1;
        }
    }

    #[invariant]
    pub fn count(&self) -> bool {
        self.readers == self.tickets.len()
    }

    #[invariant]
    pub fn current(&self) -> bool {
        forall|ticket: (nat, nat)| #[trigger] self.tickets.count(ticket) > 0 ==> ticket.1 == self.log_prefix_len
    }

    #[inductive(new)]
    fn new_inductive(post: Self) {}

    #[inductive(start)]
    fn start_inductive(pre: Self, post: Self, task: nat) {}

    #[inductive(finish)]
    fn finish_inductive(pre: Self, post: Self, task: nat, log_prefix_len: nat) {}

    #[inductive(advance)]
    fn advance_inductive(pre: Self, post: Self) {}
}}

verus! {

/// Commit one transaction after all read tickets return, then increase `log_prefix_len` within the same epoch.
pub(super) fn commit_transaction<S: CommitStore>(
    store: &StoreHandle<S, ReadWrite>,
    task_id: u64,
    writes: &Vec<(ObjId, S::Value)>,
    Tracked(invariants): Tracked<&Seq<Arc<ObjInvariant>>>,
    permits: PermitList,
    Tracked(phase): Tracked<&EpochPhase::Instance>,
    Tracked(log_prefix_len): Tracked<&mut EpochPhase::log_prefix_len>,
    Tracked(readers): Tracked<&EpochPhase::readers>,
) -> (out: CommittedEffects<S::Value>)
    requires
        old(log_prefix_len).instance_id() == phase.id(),
        old(log_prefix_len).value() == task_id,
        readers.instance_id() == phase.id(),
        readers.value() == 0,
        permits.wf(),
        permits.no_overflow(),
        write_data_objs(writes@).subset_of(permits.objs()),
        permits_match_invariants(*invariants, permits),
    ensures
        log_prefix_len.instance_id() == phase.id(),
        log_prefix_len.value() == old(log_prefix_len).value() + 1,
        out.permits().advanced_from(permits),
        out.matches(store.id(), task_id, writes@),
        forall|i: int|
            #![trigger writes@[i]]
            0 <= i < writes.len() && (forall|j: int|
                0 <= j < writes.len() && #[trigger] writes@[j].0 == writes@[i].0 ==> j == i)
                ==> out.application().store_map().contains_key(writes@[i].0)
                && out.application().store_map()[writes@[i].0] == writes@[i].1,
{
    let out = commit_effects(store, task_id, writes, Tracked(invariants), permits);
    proof {
        phase.advance(log_prefix_len, readers);
    }
    out
}

} // verus!
