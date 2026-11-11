//! One versioned dependency inside one instance of a store and between two: x starts at 10, T1 adds
//! one, T2 doubles.
//! T2 reads 11 and leaves 22 wherever T1 ran.
#[path = "../../framework/mod.rs"]
pub mod framework;
#[path = "../../verified_rt/mod.rs"]
pub mod verified_rt;
#[path = "../../distributed/versioned_dependency/mod.rs"]
pub mod versioned_dependency;

use framework::commit::commit_effects;
use framework::permissions::{permit_for, ObjInvariant, Permit, PermitList};
use framework::store::{holds, CommitStore, ReadWrite, StoreHandle};
use framework::types::*;
use framework::versioned_dependency::{relay, VersionedDependency};
use std::sync::Arc;
use verified_rt::authority_cell::AuthorityCell;
use versioned_dependency::link::Link;
use versioned_dependency::{Message, RemoteSlot};
use vstd::prelude::*;

verus! {

/// `store` holds x at its initial version with value 10, and the caller has x's permit and authority.
pub open spec fn starts_at_10<S: CommitStore<Value = u64>>(
    store: StoreHandle<S, ReadWrite>,
    x: ObjId,
    authority: Seq<Arc<ObjInvariant>>,
    permit: Permit,
) -> bool {
    &&& permit_for(permit, (x, SeqNum { value: INITIAL_VERSION }), permit.auth_id)
    &&& authority.len() == 1 && authority[0].constant() == (x, permit.auth_id)
    &&& holds(store.id(), (x, permit.version()), permit.auth_id)
    &&& store.value_at(permit.auth_id, x, permit.version()) == Some(10u64)
}

/// `store` holds x two versions later with value 22.
pub open spec fn ends_at_22<S: CommitStore<Value = u64>>(
    store: StoreHandle<S, ReadWrite>,
    x: ObjId,
    auth_id: AuthorityId,
) -> bool {
    let last = SeqNum { value: (INITIAL_VERSION + 2) as u64 };
    holds(store.id(), (x, last), auth_id) && store.value_at(auth_id, x, last) == Some(22u64)
}

/// One task as store operations: read x under its permit, write its next value, and advance the permit.
fn run<S: CommitStore<Value = u64>>(
    store: &StoreHandle<S, ReadWrite>,
    task_id: TaskId,
    x: ObjId,
    doubles: bool,
    Tracked(authority): Tracked<&Seq<Arc<ObjInvariant>>>,
    Tracked(permit): Tracked<Permit>,
) -> (out: (u64, Tracked<Permit>))
    requires
        permit_for(permit, (x, permit.version()), permit.auth_id),
        permit.version().can_advance(),
        authority.len() == 1 && authority[0].constant() == (x, permit.auth_id),
        holds(store.id(), (x, permit.version()), permit.auth_id),
        store.value_at(permit.auth_id, x, permit.version()) is Some,
        store.value_at(permit.auth_id, x, permit.version())->Some_0 < 100,
    ensures
        Some(out.0) == store.value_at(permit.auth_id, x, permit.version()),
        permit_for(out.1@, (x, permit.version().next_spec()), permit.auth_id),
        holds(store.id(), (x, permit.version().next_spec()), permit.auth_id),
        store.value_at(permit.auth_id, x, permit.version().next_spec()) == Some(
            if doubles {
                (2 * out.0) as u64
            } else {
                (out.0 + 1) as u64
            },
        ),
{
    let value = store.read_held(&x, Tracked(&permit)).unwrap();
    let mut writes = Vec::new();
    writes.push(
        (
            x,
            if doubles {
                2 * value
            } else {
                value + 1
            },
        ),
    );
    let tracked mut held = Seq::tracked_empty();
    proof {
        held.tracked_push(permit);
        assert(held[0].obj == writes@[0].0);
    }
    let committed = commit_effects(
        store,
        task_id,
        &writes,
        Tracked(authority),
        PermitList { len: 1, permits: Tracked(held) },
    );
    let (advanced, _) = committed.release(Ghost(store.id()), Ghost(task_id), Ghost(writes@));
    let PermitList { len: _, permits: Tracked(mut advanced) } = advanced;
    (value, Tracked(advanced.tracked_pop()))
}

/// A permit of another object, relabeled as x, cannot update x: `update_with_fetched` takes x's own
/// authority.
#[cfg(reject_relabeled_permit)]
pub fn relabeled_update<S: CommitStore<Value = u64>>(
    store: &StoreHandle<S, ReadWrite>,
    x: ObjId,
    value: u64,
    Tracked(authority): Tracked<&ObjInvariant>,
    Tracked(permit): Tracked<Permit>,
)
    requires
        permit.wf(),
        permit.obj != x,
        authority.constant() == (permit.obj, permit.auth_id),
        store.value_at(permit.auth_id, x, permit.version()) == Some(value),
{
    let tracked Permit { obj: _, auth_id, token } = permit;
    let tracked relabeled = Permit { obj: x, auth_id, token };
    store.update_with_fetched(x, value, Tracked(authority), Tracked(&relabeled));
}

/// T1 and T2 on one store: T1 releases x's next version into the cell that T2 takes from.
pub async fn one_store<S: CommitStore<Value = u64>>(
    store: &StoreHandle<S, ReadWrite>,
    x: ObjId,
    authority: Tracked<&Seq<Arc<ObjInvariant>>>,
    permit: Tracked<Permit>,
) -> (read: u64)
    requires
        starts_at_10(*store, x, *authority@, permit@),
    ensures
        read == 11,
        ends_at_22(*store, x, permit@.auth_id),
{
    let ghost auth_id = permit@.auth_id;
    let next = SeqNum { value: INITIAL_VERSION + 1 };
    let (cell, publish_cap, take_cap) = AuthorityCell::new(
        x,
        next,
        Ghost(auth_id),
        Ghost(store.id()),
    );
    let (_, permit) = run(store, 1, x, false, authority, permit);
    cell.release(store, publish_cap, permit);
    let ready = cell.wait(take_cap).await ;
    let permit = cell.take(store, ready);
    run(store, 2, x, true, authority, permit).0
}

/// T1 on `a` and T2 on another instance: x's next version goes from `a`'s cell into the remote
/// slot, and from the remote slot into the other instance's cell that T2 takes from.
pub async fn two_stores<S: CommitStore<Value = u64>>(
    a: &StoreHandle<S, ReadWrite>,
    other: S,
    x: ObjId,
    authority: Tracked<&Seq<Arc<ObjInvariant>>>,
    permit: Tracked<Permit>,
) -> (out: (u64, StoreHandle<S, ReadWrite>))
    requires
        starts_at_10(*a, x, *authority@, permit@),
    ensures
        out.0 == 11,
        ends_at_22(out.1, x, permit@.auth_id),
{
    let ghost auth_id = permit@.auth_id;
    let next = SeqNum { value: INITIAL_VERSION + 1 };
    let b = a.instance(other);
    let (source, publish_source, take_source) = AuthorityCell::new(
        x,
        next,
        Ghost(auth_id),
        Ghost(a.id()),
    );
    let (destination, publish_destination, take_destination) = AuthorityCell::new(
        x,
        next,
        Ghost(auth_id),
        Ghost(b.id()),
    );
    // Every message carries the permit and the value of x's next version.
    let link = Link::new(
        Ghost(
            |message: Message<u64>|
                permit_for(message.permit@, (x, next), auth_id) && a.value_at(auth_id, x, next)
                    == Some(message.value),
        ),
    );
    let slot = RemoteSlot::<S> {
        link: &link,
        obj: x,
        version: next,
        authority: Tracked(authority.borrow().tracked_borrow(0)),
    };

    let (_, permit) = run(a, 1, x, false, authority, permit);
    source.release(a, publish_source, permit);

    // At `a`: from its cell into the remote slot.
    let ready = source.wait(take_source).await ;
    // The two cells belong to different stores, so no relay joins them directly.
    #[cfg(reject_relay_across_stores)]
    relay(&source, ready, &destination, publish_destination, a);
    #[cfg(not(reject_relay_across_stores))]
    relay(&source, ready, &slot, (), a);

    let message = link.receive();
    // The other instance does not hold the version before it is updated with the fetched value,
    // so it can neither read it nor release its permit into the cell.
    #[cfg(reject_unheld_read)]
    let _ = b.read_held(&x, Tracked(message.permit.borrow()));
    #[cfg(reject_release_before_update)]
    destination.release(&b, publish_destination, message.permit);
    // At the other instance: from the remote slot into its cell.
    #[cfg(not(any(reject_relay_across_stores, reject_release_before_update)))]
    relay(&slot, message, &destination, publish_destination, &b);

    let permit = destination.wait_and_take(take_destination).await ;
    let (read, _) = run(&b, 2, x, true, authority, permit);
    (read, b)
}

} // verus!
