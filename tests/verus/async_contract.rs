//! Positive and negative controls for tracked values across real await points.
#[path = "../../framework/mod.rs"]
pub mod framework;
#[path = "../../verified_rt/mod.rs"]
pub mod verified_rt;

use framework::permissions::Permit;
use framework::types::*;
use verified_rt::authority_cell::AuthorityCell;
use vstd::prelude::*;

verus! {

/// The taker receives a permit for the published object, version, and authority.
pub async fn permit_handoff(obj: ObjId, version: SeqNum, permit: Tracked<Permit>)
    requires
        permit@.wf(),
        permit@.obj == obj,
        permit@.version() == version,
{
    let Tracked(permit) = permit;
    let ghost auth_id = permit.auth_id;
    let (cell, Tracked(publish_cap), take_cap) = AuthorityCell::new(obj, version, Ghost(auth_id));
    cell.publish_permit(Tracked(publish_cap), Tracked(permit));
    let Tracked(received) = cell.wait_and_take(take_cap).await ;
    assert(received.obj == obj && received.version() == version && received.auth_id == auth_id);
    #[cfg(reject_async_token_identity)]
    assert(received.version() != version);

    #[cfg(reject_async_token_reuse)]
    {
        cell.publish_permit(Tracked(publish_cap), Tracked(received));
    }
}

async fn positive(value: u64) -> (result: u64)
    requires
        value > 0,
    ensures
        result == value,
{
    value
}

#[cfg(reject_async_precondition)]
pub fn invalid_future() {
    let _ = positive(0);
}

async fn initial_permission(permit: Tracked<framework::permissions::Permit>)
    requires
        permit@.wf(),
        permit@.version().value == framework::types::INITIAL_VERSION,
{
    use verified_rt::authority_cell::{PriorCell, PriorToken};
    let cell = PriorCell::Initial(Ghost((permit@.obj, permit@.auth_id)));
    let Tracked(permit) = permit;
    let tracked token = PriorToken::Initial(permit);
    let Tracked(received) = cell.wait_and_take(Tracked(token)).await ;
    assert(received.obj == permit.obj);
    assert(received.auth_id == permit.auth_id);
    assert(received.version().value == framework::types::INITIAL_VERSION);
    #[cfg(reject_initial_reuse)]
    let _ = cell.wait_and_take(Tracked(token)).await ;
}

#[cfg(reject_initial_version)]
async fn non_initial_permission(permit: Tracked<framework::permissions::Permit>)
    requires
        permit@.wf(),
        permit@.version().value > framework::types::INITIAL_VERSION,
{
    use verified_rt::authority_cell::{PriorCell, PriorToken};
    let cell = PriorCell::Initial(Ghost((permit@.obj, permit@.auth_id)));
    let Tracked(permit) = permit;
    let _ = cell.wait_and_take(Tracked(PriorToken::Initial(permit))).await ;
}

} // verus!
