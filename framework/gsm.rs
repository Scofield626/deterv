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
            require version.value >= INITIAL_VERSION;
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

    #[invariant]
    pub fn bounded(&self) -> bool {
        self.authority.value >= INITIAL_VERSION
    }

    #[inductive(new)]
    fn new_inductive(post: Self, object: ObjId, version: SeqNum) {}

    #[inductive(advance)]
    fn advance_inductive(pre: Self, post: Self) {}
}}

verus! {

/// Object identities remain fixed throughout one initialized run.
pub open spec fn well_formed(objects: IMap<ObjId, ObjectVersion::State>) -> bool {
    forall|obj: ObjId| #[trigger]
        objects.contains_key(obj) ==> objects[obj].object == obj && objects[obj].invariant()
}

/// Omit initial entries, matching the sequential model's sparse representation.
pub open spec fn head(objects: IMap<ObjId, ObjectVersion::State>) -> IMap<ObjId, SeqNum> {
    IMap::new(
        |obj: ObjId| objects.contains_key(obj) && objects[obj].authority.value > INITIAL_VERSION,
        |obj: ObjId| objects[obj].authority,
    )
}

} // verus!
