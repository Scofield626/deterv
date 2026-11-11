//! The version handoff contract: one slot's permit moves from the store that releases it to the
//! store that takes it, and the taking store then holds the slot.
use super::permissions::{permit_for, Permit};
use super::store::{holds, CommitStore, ReadWrite, StoreHandle};
use super::types::*;
use vstd::prelude::*;

verus! {

/// One slot's permit: released at `source`, taken at `destination`.
/// A take follows a wait, which each implementation provides and which yields a `Ready`.
pub trait Handoff<S: CommitStore> {
    /// The one-shot right to release.
    type ReleaseCap;

    /// What a completed wait yields.
    type Ready;

    spec fn slot(&self) -> ObjKey;

    spec fn auth_id(&self) -> AuthorityId;

    /// The identity of the store that releases the permit.
    spec fn source(&self) -> int;

    /// The identity of the store that takes the permit.
    spec fn destination(&self) -> int;

    /// `cap` releases this handoff from `store`.
    spec fn can_release(&self, store: &StoreHandle<S, ReadWrite>, cap: Self::ReleaseCap) -> bool;

    /// `ready` lets `store` take this handoff.
    spec fn can_take(&self, store: &StoreHandle<S, ReadWrite>, ready: Self::Ready) -> bool;

    /// Give up the slot's permit at the source, which holds the slot.
    fn release(
        &self,
        store: &StoreHandle<S, ReadWrite>,
        cap: Self::ReleaseCap,
        permit: Tracked<Permit>,
    )
        requires
            store.id() == self.source(),
            self.can_release(store, cap),
            permit_for(permit@, self.slot(), self.auth_id()),
            holds(self.source(), self.auth_id(), self.slot().0, self.slot().1),
    ;

    /// Receive the slot's permit at the destination, which then holds the slot.
    fn take(&self, store: &StoreHandle<S, ReadWrite>, ready: Self::Ready) -> (permit: Tracked<
        Permit,
    >)
        requires
            store.id() == self.destination(),
            self.can_take(store, ready),
        ensures
            permit_for(permit@, self.slot(), self.auth_id()),
            holds(self.destination(), self.auth_id(), self.slot().0, self.slot().1),
    ;
}

/// Move a slot's permit from handoff `a` into handoff `b`, at the store where `a` ends and `b`
/// starts.
pub fn relay<S: CommitStore, A: Handoff<S>, B: Handoff<S>>(
    a: &A,
    ready: A::Ready,
    b: &B,
    cap: B::ReleaseCap,
    store: &StoreHandle<S, ReadWrite>,
)
    requires
        a.can_take(store, ready),
        b.can_release(store, cap),
        a.slot() == b.slot(),
        a.auth_id() == b.auth_id(),
        a.destination() == store.id(),
        b.source() == store.id(),
{
    b.release(store, cap, a.take(store, ready))
}

} // verus!
