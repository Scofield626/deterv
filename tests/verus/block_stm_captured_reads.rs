#[path = "../../framework/mod.rs"]
mod framework;
#[path = "../../verified_block_stm/mod.rs"]
mod verified_block_stm;

use std::collections::BTreeMap;
use std::sync::Arc;
use verified_block_stm::captured_reads::CapturedReads;
use verified_block_stm::reads::Origin;
use verified_block_stm::versions::{mark_estimate, publish};
use vstd::prelude::*;

verus! {

pub fn first_read_survives_replacement() {
    let mut writes = BTreeMap::new();
    let initial = None;
    let mut reads = CapturedReads::<u64>::new(3);
    publish(&mut writes, 1, 0, Arc::new(10u64));
    let first = reads.get(7, &writes, &initial).unwrap();
    assert(writes@.contains_key(1));
    assert(first.origin == Origin::Published { writer: 1, incarnation: 0 });
    assert(*first.value.unwrap() == 10);
    publish(&mut writes, 1, 1, Arc::new(20));
    let repeated = reads.get(7, &writes, &initial).unwrap();
    assert(repeated == first);
    #[cfg(reject_blockstm_recaptured_value)]
    assert(*repeated.value.unwrap() == 20);
    #[cfg(reject_blockstm_recaptured_origin)]
    assert(repeated.origin == Origin::Published { writer: 1, incarnation: 1 });
    mark_estimate(&mut writes, 1);
    let cached = reads.get(7, &writes, &initial);
    assert(cached == Ok(first));
    let dependency = reads.get(8, &writes, &initial);
    assert(writes@.contains_key(1));
    assert(dependency == Err(1u32));
    assert(!reads.entries().contains_key(8));
    assert(reads.reader() == 3);
    #[cfg(reject_blockstm_cached_dependency)]
    assert(reads.entries().contains_key(8));
    publish(&mut writes, 1, 2, Arc::new(30));
    let resumed = reads.get(8, &writes, &initial).unwrap();
    assert(writes@.contains_key(1));
    assert(resumed.origin == Origin::Published { writer: 1, incarnation: 2 });
    assert(*resumed.value.unwrap() == 30);
    assert(reads.entries()[7] == first);
}

pub fn absence_and_fresh_attempt() {
    let mut writes = BTreeMap::new();
    let initial = None;
    let mut reads = CapturedReads::<u64>::new(2);
    let absent = reads.get(9, &writes, &initial).unwrap();
    assert(absent.origin == Origin::Initial);
    assert(absent.value is None);
    assert(reads.entries().contains_key(9));
    #[cfg(reject_blockstm_omitted_absence)]
    assert(reads.entries().is_empty());
    publish(&mut writes, 0, 0, Arc::new(42u64));
    let repeated = reads.get(9, &writes, &initial).unwrap();
    assert(repeated == absent);
    let mut retry = CapturedReads::<u64>::new(2);
    assert(retry.entries().is_empty());
    let fresh = retry.get(9, &writes, &initial).unwrap();
    assert(writes@.contains_key(0));
    assert(fresh.origin == Origin::Published { writer: 0, incarnation: 0 });
    assert(*fresh.value.unwrap() == 42);
    #[cfg(reject_blockstm_retry_absence)]
    assert(fresh.value is None);
}

} // verus!
