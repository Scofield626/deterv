//! Committed versions form the product of independent object protocols.
//!
//! Each object has a shared authority and one transferable permit token.
//! Like an authoritative resource algebra, the protocol connects shared authority
//! to a separately owned token. Here, both tokens agree on the exact version.
//! The TSM generates their update operation from the declared GSM transition,
//! making the connection between token updates and the state model explicit.
//! Task completion and dependency registration remain runtime obligations.
use super::types::*;
use verus_state_machines_macros::tokenized_state_machine;
use vstd::prelude::*;

tokenized_state_machine! { ObjectVersion {
    fields {
        #[sharding(constant)]
        pub object: ObjId,
        #[sharding(variable)]
        pub authority: SeqNum,
        #[sharding(variable)]
        pub permit: SeqNum,
    }

    init! {
        new(object: ObjId, version: SeqNum) {
            init object = object;
            init authority = version;
            init permit = version;
        }
    }

    transition! {
        advance() {
            require pre.permit.value < MAX_VERSION;
            update authority = pre.permit.next_spec();
            update permit = pre.permit.next_spec();
        }
    }

    #[invariant]
    pub fn agreement(&self) -> bool {
        self.authority == self.permit
    }

    #[inductive(new)]
    fn new_inductive(post: Self, object: ObjId, version: SeqNum) {}

    #[inductive(advance)]
    fn advance_inductive(pre: Self, post: Self) {}
}}
