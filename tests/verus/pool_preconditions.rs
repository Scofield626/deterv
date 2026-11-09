#[path = "../../framework/mod.rs"]
pub mod framework;
#[path = "../../verified_rt/pool.rs"]
mod pool;

use pool::{Joins, LocalFuture, TrustedPool};
use vstd::prelude::*;

verus! {

async fn answer() -> (value: u64)
    ensures
        value == 42,
{
    42
}

pub fn normal_workers(pool: &TrustedPool) {
    let _ = pool.submit_job(|| LocalFuture::new(answer()), Ghost(0));
    pool.submit_detached(|| LocalFuture::new(answer()));
}

#[cfg(any(reject_submit, reject_detached))]
pub fn impossible_factory(pool: &TrustedPool) {
    let worker = || -> LocalFuture<u64>
        requires
            false,
        { LocalFuture::new(answer()) };
    #[cfg(reject_submit)]
    let _ = pool.submit_job(worker, Ghost(0));
    #[cfg(reject_detached)]
    pool.submit_detached(worker);
}

pub fn successful_join(pool: &TrustedPool) {
    let worker = || -> (future: LocalFuture<u64>)
        ensures
            forall|value: u64| #[trigger] future.predicate(value) ==> value == 42,
        { LocalFuture::new(answer()) };
    let tracked mut joins = Joins::new();
    if let Ok(value) = pool.submit_job(worker, Ghost(0)).join_next(Tracked(&mut joins)) {
        assert(value == 42);
    }
}

} // verus!
