//! The versioned dependency contract: one slot's permit moves from the store that releases it to
//! the store that takes it, and the taking store then holds the slot.
use super::permissions::{permit_for, Permit};
use super::store::{holds, CommitStore, ReadWrite, StoreHandle};
use super::types::*;
use vstd::prelude::*;

verus! {

/// One slot's permit: released at a store that holds the slot, taken at a store that then holds it.
/// A take follows a wait, which each implementation provides and which yields a `Ready`.
pub trait VersionedDependency<S: CommitStore> {
    /// The one-shot right to release.
    type ReleaseCap;

    /// What a completed wait yields.
    type Ready;

    spec fn slot(&self) -> ObjKey;

    spec fn auth_id(&self) -> AuthorityId;

    /// `cap` releases this dependency from `store`.
    spec fn can_release(&self, store: &StoreHandle<S, ReadWrite>, cap: Self::ReleaseCap) -> bool;

    /// `ready` lets `store` take this dependency.
    spec fn can_take(&self, store: &StoreHandle<S, ReadWrite>, ready: Self::Ready) -> bool;

    /// Give up the slot's permit at `store`, which holds the slot.
    fn release(
        &self,
        store: &StoreHandle<S, ReadWrite>,
        cap: Self::ReleaseCap,
        permit: Tracked<Permit>,
    )
        requires
            self.can_release(store, cap),
            permit_for(permit@, self.slot(), self.auth_id()),
            holds(store.id(), self.slot(), self.auth_id()),
    ;

    /// Receive the slot's permit at `store`, which then holds the slot.
    fn take(&self, store: &StoreHandle<S, ReadWrite>, ready: Self::Ready) -> (permit: Tracked<
        Permit,
    >)
        requires
            self.can_take(store, ready),
        ensures
            permit_for(permit@, self.slot(), self.auth_id()),
            holds(store.id(), self.slot(), self.auth_id()),
    ;
}

/// Move a slot's permit from dependency `a` into dependency `b`, at the store where `a` ends and
/// `b` starts.
pub fn relay<S: CommitStore, A: VersionedDependency<S>, B: VersionedDependency<S>>(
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
{
    b.release(store, cap, a.take(store, ready))
}

} // verus!
