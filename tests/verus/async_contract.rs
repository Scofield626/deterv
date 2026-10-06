//! Positive and negative controls for tracked values across real await points.
#[path = "../../framework/mod.rs"]
pub mod framework;
#[path = "../../verified_rt/mod.rs"]
pub mod verified_rt;

use verified_rt::signal::GhostOneShot;
use vstd::prelude::*;

verus! {

pub tracked struct Token {
    pub ghost id: u64,
}

pub async fn token_handoff(id: u64) {
    let channel = GhostOneShot::new(Ghost(|token: Token| token.id == id));
    let tracked token = Token { id };
    channel.send(Tracked(token));
    let Tracked(received) = channel.wait().await ;
    assert(received.id == id);
    #[cfg(reject_async_token_identity)]
    assert(received.id != id);

    #[cfg(reject_async_token_reuse)]
    {
        channel.send(Tracked(received));
        channel.send(Tracked(received));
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

} // verus!
