#[path = "../../framework/mod.rs"]
mod framework;
#[path = "../../verified_block_stm/mod.rs"]
mod verified_block_stm;

use std::collections::BTreeMap;
use verified_block_stm::reads::{read, Entry, Origin, Read};
use verified_block_stm::versions::{mark_estimate, publish, remove};
use vstd::prelude::*;

verus! {

pub fn replacement_and_removal() {
    let mut writes = BTreeMap::new();
    publish(&mut writes, 0, 0, 10u64);
    publish(&mut writes, 2, 0, 20);
    let initial = Some(7u64);
    mark_estimate(&mut writes, 2);
    let blocked = read(&writes, &initial, 3);
    assert(writes@.contains_key(2));
    assert(blocked == Read::<u64>::Dependency(2));
    assert(writes@[0] == Entry { incarnation: 0, value: 10, estimate: false });
    assert(writes@[2].value == 20);
    #[cfg(reject_blockstm_estimate_value)]
    assert(writes@[2].value == 10);
    #[cfg(reject_blockstm_same_incarnation)]
    publish(&mut writes, 2, 0, 30);
    publish(&mut writes, 2, 1, 30);
    let updated = read(&writes, &initial, 3);
    assert(writes@.contains_key(2));
    assert(updated is Value);
    assert(updated->Value_origin == Origin::Published { writer: 2, incarnation: 1 });
    assert(*updated->Value_value.unwrap() == 30);
    #[cfg(reject_blockstm_retained_estimate)]
    assert(updated is Dependency);
    remove(&mut writes, 2);
    let earlier = read(&writes, &initial, 3);
    assert(writes@.contains_key(0));
    assert(earlier is Value);
    assert(earlier->Value_origin == Origin::Published { writer: 0, incarnation: 0 });
    assert(*earlier->Value_value.unwrap() == 10);
    #[cfg(reject_blockstm_removed_writer)]
    assert(writes@.contains_key(2));
    remove(&mut writes, 0);
    let base = read(&writes, &initial, 3);
    assert(base is Value);
    assert(base->Value_origin == Origin::Initial);
    assert(*base->Value_value.unwrap() == 7);
}

pub fn boundary_incarnations() {
    let mut writes = BTreeMap::new();
    publish(&mut writes, u32::MAX, u32::MAX, 0u64);
    mark_estimate(&mut writes, u32::MAX);
    mark_estimate(&mut writes, u32::MAX);
    assert(writes@[u32::MAX].incarnation == u32::MAX);
    #[cfg(reject_blockstm_incarnation_regression)]
    publish(&mut writes, u32::MAX, 0, 1);
    remove(&mut writes, u32::MAX);
    assert(writes@.is_empty());
    #[cfg(reject_blockstm_missing_entry)]
    mark_estimate(&mut writes, 0);
}

} // verus!
