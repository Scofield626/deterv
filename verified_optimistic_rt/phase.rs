#![verifier::deprecated_postcondition_mut_ref_style(true)]
//! Read tickets prevent the coordinator from advancing while an attempt is running.
//!
//! An attempt reads shared store state directly, without a separate snapshot.
//! A prefix label alone does not prove that the prefix stayed current throughout those reads.
//! A commit between reads could otherwise mix values from two committed prefixes.
//!
//! One protocol instance covers an epoch, including initial speculation and retries.
//! Each attempt holds a read ticket until the coordinator joins it and retires the ticket.
//! `commit_transaction` requires zero active tickets before applying writes and advancing the prefix.
//! The tickets are proof-only; worker joins provide the runtime ordering.
use crate::framework::commit::{commit_effects, permits_match_invariants};
use crate::framework::permissions::{ObjInvariant, PermitList};
use crate::framework::store::{write_data_objs, CommitStore, ReadWrite, StoreHandle, StoreWitness};
use crate::framework::types::ObjId;
use std::sync::Arc;
use verus_state_machines_macros::tokenized_state_machine;
use vstd::multiset::Multiset;
use vstd::prelude::*;

tokenized_state_machine! { EpochPhase {
    fields {
        #[sharding(variable)]
        pub prefix: nat,
        #[sharding(variable)]
        pub readers: nat,
        /// Each ticket stores the input position and committed prefix length.
        #[sharding(multiset)]
        pub tickets: Multiset<(nat, nat)>,
    }

    init! {
        new() {
            init prefix = 0;
            init readers = 0;
            init tickets = Multiset::empty();
        }
    }

    transition! {
        start(task: nat) {
            update readers = pre.readers + 1;
            add tickets += {(task, pre.prefix)};
        }
    }

    transition! {
        finish(task: nat, prefix: nat) {
            remove tickets -= {(task, prefix)};
            assert(pre.readers > 0);
            assert(prefix == pre.prefix);
            update readers = (pre.readers - 1) as nat;
        }
    }

    transition! {
        advance() {
            require pre.readers == 0;
            update prefix = pre.prefix + 1;
        }
    }

    #[invariant]
    pub fn count(&self) -> bool {
        self.readers == self.tickets.len()
    }

    #[invariant]
    pub fn current(&self) -> bool {
        forall|ticket: (nat, nat)| #[trigger] self.tickets.count(ticket) > 0 ==> ticket.1 == self.prefix
    }

    #[inductive(new)]
    fn new_inductive(post: Self) {}

    #[inductive(start)]
    fn start_inductive(pre: Self, post: Self, task: nat) {}

    #[inductive(finish)]
    fn finish_inductive(pre: Self, post: Self, task: nat, prefix: nat) {}

    #[inductive(advance)]
    fn advance_inductive(pre: Self, post: Self) {}
}}

verus! {

/// Apply one transaction only after every read ticket has returned, then advance the prefix.
pub(super) fn commit_transaction<S: CommitStore>(
    store: &StoreHandle<S, ReadWrite>,
    task_id: u64,
    writes: &Vec<(ObjId, S::Value)>,
    Tracked(invariants): Tracked<&Seq<Arc<ObjInvariant>>>,
    permits: PermitList,
    Tracked(phase): Tracked<&EpochPhase::Instance>,
    Tracked(prefix): Tracked<&mut EpochPhase::prefix>,
    Tracked(readers): Tracked<&EpochPhase::readers>,
) -> (out: (PermitList, Tracked<StoreWitness<S::Value>>))
    requires
        old(prefix).instance_id() == phase.id(),
        old(prefix).value() == task_id,
        readers.instance_id() == phase.id(),
        readers.value() == 0,
        permits.wf(),
        permits.no_overflow(),
        write_data_objs(writes@).subset_of(permits.objs()),
        permits_match_invariants(*invariants, permits),
    ensures
        prefix.instance_id() == phase.id(),
        prefix.value() == old(prefix).value() + 1,
        out.0.advanced_from(permits),
        forall|i: int|
            #![trigger writes@[i]]
            0 <= i < writes.len() && (forall|j: int|
                0 <= j < writes.len() && #[trigger] writes@[j].0 == writes@[i].0 ==> j == i)
                ==> out.1@.store_map().contains_key(writes@[i].0)
                && out.1@.store_map()[writes@[i].0] == writes@[i].1,
{
    let out = commit_effects(store, task_id, writes, Tracked(invariants), permits);
    proof {
        phase.advance(prefix, readers);
    }
    out
}

} // verus!
