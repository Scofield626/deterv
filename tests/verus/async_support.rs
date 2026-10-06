//! Reproduce the pinned Verus release's async limits without the runtime.
use std::future::Future;
use vstd::prelude::*;

verus! {

async fn answer() -> (value: u64)
    ensures
        value == 42,
{
    42
}

pub async fn await_answer() {
    let value = answer().await ;
    assert(value == 42);
}

#[cfg(probe_async_block)]
pub async fn async_block() {
    let future = async { 42u64 };
    let _ = future.await ;
}

#[cfg(probe_async_parameter)]
pub async fn tracked_parameter(Tracked(value): Tracked<u64>) {
}

#[cfg(probe_future_send)]
#[verifier::external_body]
fn require_send<F: Future<Output = u64> + Send>(future: F) {
}

#[cfg(probe_future_send)]
pub fn future_send() {
    require_send(answer());
}

} // verus!
