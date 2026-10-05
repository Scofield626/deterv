#[path = "../../verified_rt/pool.rs"]
mod pool;

use pool::{LocalFuture, TrustedPool};
use vstd::prelude::*;

verus! {

async fn answer() -> (value: u64)
    ensures
        value == 42,
{
    42
}

pub fn normal_workers(pool: &TrustedPool) {
    let _ = pool.submit(|| LocalFuture::new(answer()));
    pool.submit_detached(|| LocalFuture::new(answer()));
}

#[cfg(any(reject_submit, reject_detached))]
pub fn impossible_factory(pool: &TrustedPool) {
    let worker = || -> LocalFuture<u64>
        requires
            false,
        { LocalFuture::new(answer()) };
    #[cfg(reject_submit)]
    let _ = pool.submit(worker);
    #[cfg(reject_detached)]
    pool.submit_detached(worker);
}

pub fn successful_join(pool: &TrustedPool) {
    let worker = || -> (future: LocalFuture<u64>)
        ensures
            forall|value: u64| #[trigger] future.predicate(value) ==> value == 42,
        { LocalFuture::new(answer()) };
    if let Ok(value) = pool.submit(worker).join() {
        assert(value == 42);
        #[cfg(reject_join_result)]
        assert(value == 41);
    }
}

pub async fn successful_async_join(pool: &TrustedPool) {
    let worker = || -> (future: LocalFuture<u64>)
        ensures
            forall|value: u64| #[trigger] future.predicate(value) ==> value == 42,
        { LocalFuture::new(answer()) };
    if let Ok(value) = pool.submit(worker).join_async().await  {
        assert(value == 42);
        #[cfg(reject_async_join_result)]
        assert(value == 41);
    }
}

} // verus!
