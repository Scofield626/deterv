//! Versioned dependency between the stores of two nodes.
//!
//! A `RemoteSlot` is the `VersionedDependency` of one `(object, version)` slot over a link: its
//! release reads the slot's value at the source and sends it with the permit, and its take updates
//! the destination with the fetched value. An `AuthorityCell` is the `VersionedDependency` inside
//! one store.
//!
//! `relay` joins two dependencies at the store where the first ends and the second starts, so a
//! consumer on another node takes from a cell of its own store:
//! `cell at P -> relay -> remote slot -> relay -> cell at C`.
//!
//! - `link.rs`: the trusted channel between nodes
#![deny(unsafe_code)]
pub mod link;

use crate::framework::permissions::{permit_for, ObjInvariant, Permit};
use crate::framework::store::{CommitStore, ReadWrite, StoreHandle};
use crate::framework::types::*;
use crate::framework::versioned_dependency::VersionedDependency;
use link::Link;
use vstd::prelude::*;

verus! {

/// What a link carries for one slot: its value and its permit.
/// `obj` and `version` are routing labels: the receiving node finds the slot's dependency by them.
pub struct Message<V> {
    pub obj: ObjId,
    pub version: SeqNum,
    pub value: V,
    pub permit: Tracked<Permit>,
}

/// A versioned dependency between two stores over a link. `Link::receive` is its wait.
pub struct RemoteSlot<'a, S: CommitStore> {
    pub link: &'a Link<Message<S::Value>>,
    pub obj: ObjId,
    pub version: SeqNum,
    pub authority: Tracked<&'a ObjInvariant>,
}

impl<'a, S: CommitStore> VersionedDependency<S> for RemoteSlot<'a, S> {
    type ReleaseCap = ();

    type Ready = Message<S::Value>;

    open spec fn slot(&self) -> ObjKey {
        (self.obj, self.version)
    }

    open spec fn auth_id(&self) -> AuthorityId {
        self.authority@.constant().1
    }

    /// `store` has a value for the slot, and the link carries this slot's permit with that value.
    open spec fn can_release(&self, store: &StoreHandle<S, ReadWrite>, cap: ()) -> bool {
        let value = store.value_at(self.auth_id(), self.obj, self.version);
        &&& value is Some
        &&& forall|permit: Tracked<Permit>|
            permit_for(permit@, self.slot(), self.auth_id()) ==> #[trigger] self.link.predicate(
                Message { obj: self.obj, version: self.version, value: value->Some_0, permit },
            )
    }

    /// The message has this slot's permit and the value `store` has for it, and the slot's
    /// authority is the object's.
    open spec fn can_take(
        &self,
        store: &StoreHandle<S, ReadWrite>,
        ready: Message<S::Value>,
    ) -> bool {
        &&& self.authority@.constant().0 == self.obj
        &&& permit_for(ready.permit@, self.slot(), self.auth_id())
        &&& store.value_at(self.auth_id(), self.obj, self.version) == Some(ready.value)
    }

    /// Read the slot's value and send it with the permit.
    fn release(&self, store: &StoreHandle<S, ReadWrite>, cap: (), permit: Tracked<Permit>) {
        let value = store.read_held(&self.obj, Tracked(permit.borrow())).unwrap();
        self.link.send(Message { obj: self.obj, version: self.version, value, permit });
    }

    /// Update the store with the fetched value.
    fn take(&self, store: &StoreHandle<S, ReadWrite>, ready: Message<S::Value>) -> (permit: Tracked<
        Permit,
    >) {
        store.update_with_fetched(
            self.obj,
            ready.value,
            Tracked(self.authority.borrow()),
            Tracked(ready.permit.borrow()),
        );
        ready.permit
    }
}

} // verus!
