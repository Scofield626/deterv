//! Clients of `StoreHandle::genesis`: two instances that both hold x's initial version.
#[path = "../../framework/mod.rs"]
pub mod framework;

use framework::commit::commit_effects;
use framework::permissions::{init_obj_invariant, Permit, PermitList};
use framework::store::{holds_initial, CommitStore, ReadWrite, StoreHandle};
use framework::types::*;
use std::sync::Arc;
use vstd::prelude::*;

verus! {

pub fn clients<S: CommitStore<Value = u64>>(
    a: StoreHandle<S, ReadWrite>,
    other: S,
    third: S,
    x: ObjId,
    y: ObjId,
)
    requires
        holds_initial(a.id()),
        x != y,
{
    let first = SeqNum { value: INITIAL_VERSION };
    let tracked (authority, permit) = init_obj_invariant(x, first, 0);
    let tracked (_, permit_y) = init_obj_invariant(y, first, 0);
    let ghost auth_ids = IMap::<ObjId, AuthorityId>::empty().insert(x, permit.auth_id).insert(
        y,
        permit_y.auth_id,
    );
    let b = a.genesis(other, Ghost(auth_ids));

    // Both instances hold x's initial version, so both reads return its initial value.
    assert(auth_ids.contains_key(x));
    let at_a = a.read_held(&x, Tracked(&permit));
    let at_b = b.read_held(&x, Tracked(&permit));
    assert(at_a == at_b);

    // Another object's permit, relabeled as x, does not read x at the new instance.
    #[cfg(reject_relabeled_read)]
    {
        let tracked Permit { obj: _, auth_id, token } = permit_y;
        let tracked relabeled = Permit { obj: x, auth_id, token };
        let _ = b.read_held(&x, Tracked(&relabeled));
    }

    // Write 11 to x at `a`, which advances x's permit.
    let mut writes = Vec::new();
    writes.push((x, 11));
    let tracked mut authorities = Seq::tracked_empty();
    let tracked mut held = Seq::tracked_empty();
    proof {
        authorities.tracked_push(Arc::new(authority));
        held.tracked_push(permit);
        assert(held[0].obj == writes@[0].0);
    }
    let permits = PermitList { len: 1, permits: Tracked(held) };
    let committed = commit_effects(&a, 1, &writes, Tracked(&authorities), permits);
    let (advanced, _) = committed.release(Ghost(a.id()), Ghost(1), Ghost(writes@));
    let PermitList { len: _, permits: Tracked(mut advanced) } = advanced;
    let tracked permit = advanced.tracked_pop();

    // An authority created after that write, as a later run has, starts on the 11 that `a` has.
    // The other instance still has x's initial bytes: it does not hold that authority's initial
    // version, and it cannot be copied into an instance that does.
    #[cfg(any(reject_later_authority, reject_chained_genesis))]
    {
        let tracked (_, later) = init_obj_invariant(x, first, 0);
        #[cfg(reject_later_authority)]
        let _ = b.read_held(&x, Tracked(&later));
        #[cfg(reject_chained_genesis)]
        let _ = b.genesis(
            third,
            Ghost(IMap::<ObjId, AuthorityId>::empty().insert(x, later.auth_id)),
        );
    }

    // After a write at one instance, the other still has x's initial bytes: it cannot read x under
    // the advanced permit.
    #[cfg(reject_stale_read)]
    let _ = b.read_held(&x, Tracked(&permit));

    // Its initial bytes are not x's value at the new version.
    #[cfg(reject_stale_value)]
    assert(b.value_at(permit.auth_id, x, first) == Some(11u64));

    // Two instances that hold the same initial versions are consistent.
    #[cfg(reject_contradiction)]
    assert(false);
}

} // verus!
