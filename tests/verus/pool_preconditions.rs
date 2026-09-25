// Copyright (c) Mysten Labs, Inc.
// SPDX-License-Identifier: Apache-2.0
#[path = "../../verified_rt/pool.rs"]
mod pool;

use pool::TrustedPool;
use vstd::prelude::*;

verus! {

pub fn normal_workers(pool: &TrustedPool) {
    let _ = pool.submit(|| 42u64);
    pool.submit_detached(|| {});
}

#[cfg(reject_submit)]
pub fn impossible_submit(pool: &TrustedPool) {
    let worker = || -> (result: u64)
        requires
            false,
        {
            let empty: Vec<u64> = Vec::new();
            empty[0]
        };
    let _ = pool.submit(worker);
}

#[cfg(reject_detached)]
pub fn impossible_detached(pool: &TrustedPool) {
    let worker = ||
        requires
            false,
        {
            let empty: Vec<u64> = Vec::new();
            let _ = empty[0];
        };
    pool.submit_detached(worker);
}

pub fn successful_join(pool: &TrustedPool) {
    let worker = || -> (value: u64)
        ensures
            value == 42,
        { 42 };
    if let Ok(value) = pool.submit(worker).join() {
        proof {
            assert(value == 42);
            #[cfg(reject_join_result)]
            assert(value == 41);
        }
    }
}

} // verus!
