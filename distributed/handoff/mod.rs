//! Version handoff between the stores of two nodes.
//!
//! A `LinkSlot` is the `Handoff` of one `(object, version)` slot over a link: its release reads
//! the slot's value at the source and sends it with the permit, and its take installs the value
//! at the destination. An `AuthorityCell` is the `Handoff` inside one store.
//!
//! `relay` joins two handoffs at the store where the first ends and the second starts, so a
//! consumer on another node takes from a cell of its own store:
//! `cell at P -> relay -> link slot -> relay -> cell at C`.
//!
//! - `link.rs`: the trusted channel between nodes
#![deny(unsafe_code)]
pub mod link;

use crate::framework::handoff::Handoff;
use crate::framework::permissions::{permit_for, ObjInvariant, Permit};
use crate::framework::store::{CommitStore, ReadWrite, StoreHandle};
use crate::framework::types::*;
use link::Link;
use vstd::prelude::*;

verus! {

/// What a link carries for one slot: the slot, its value, and its permit.
pub struct Message<V> {
    pub obj: ObjId,
    pub version: SeqNum,
    pub value: V,
    pub permit: Tracked<Permit>,
}

/// A handoff between two stores over a link. `Link::receive` is its wait.
#[verifier::reject_recursive_types(S)]
pub struct LinkSlot<'a, S: CommitStore> {
    pub link: &'a Link<Message<S::Value>>,
    pub obj: ObjId,
    pub version: SeqNum,
    pub authority: Tracked<&'a ObjInvariant>,
    pub source: Ghost<int>,
    pub destination: Ghost<int>,
}

impl<'a, S: CommitStore> Handoff<S> for LinkSlot<'a, S> {
    type ReleaseCap = ();

    type Ready = Message<S::Value>;

    open spec fn slot(&self) -> ObjKey {
        (self.obj, self.version)
    }

    open spec fn auth_id(&self) -> AuthorityId {
        self.authority@.constant().1
    }

    open spec fn source(&self) -> int {
        self.source@
    }

    open spec fn destination(&self) -> int {
        self.destination@
    }

    /// The link carries this slot's permit with the value `store` has for the slot.
    open spec fn can_release(&self, store: &StoreHandle<S, ReadWrite>, cap: ()) -> bool {
        forall|value: S::Value, permit: Tracked<Permit>|
            permit_for(permit@, self.slot(), self.auth_id()) && store.value_at(
                self.auth_id(),
                self.obj,
                self.version,
            ) == Some(value) ==> #[trigger] self.link.predicate(
                Message { obj: self.obj, version: self.version, value, permit },
            )
    }

    /// The message names this slot and has its permit and the value `store` has for it, and the
    /// slot's authority is the object's.
    open spec fn can_take(
        &self,
        store: &StoreHandle<S, ReadWrite>,
        ready: Message<S::Value>,
    ) -> bool {
        &&& self.authority@.constant().0 == self.obj
        &&& (ready.obj, ready.version) == self.slot()
        &&& permit_for(ready.permit@, self.slot(), self.auth_id())
        &&& store.value_at(self.auth_id(), self.obj, self.version) == Some(ready.value)
    }

    /// Read the slot's value and send it with the permit.
    /// An absent object has no value to install, so nothing is sent.
    fn release(&self, store: &StoreHandle<S, ReadWrite>, cap: (), permit: Tracked<Permit>) {
        if let Some(value) = store.read_held(&self.obj, Tracked(permit.borrow())) {
            self.link.send(Message { obj: self.obj, version: self.version, value, permit });
        }
    }

    /// Install the received value.
    fn take(&self, store: &StoreHandle<S, ReadWrite>, ready: Message<S::Value>) -> (permit: Tracked<
        Permit,
    >) {
        store.install(
            self.obj,
            ready.value,
            Tracked(self.authority.borrow()),
            Tracked(ready.permit.borrow()),
        );
        ready.permit
    }
}

} // verus!
