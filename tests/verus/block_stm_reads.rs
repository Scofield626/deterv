#[path = "../../framework/mod.rs"]
mod framework;
#[path = "../../verified_block_stm/mod.rs"]
mod verified_block_stm;

use std::collections::BTreeMap;
use verified_block_stm::reads::{read, Entry, Origin, Read};
use vstd::prelude::*;

verus! {

pub fn nearest_writer_and_estimate() {
    let mut writes = BTreeMap::new();
    writes.insert(1u32, Entry { incarnation: 2, value: 10u64, estimate: false });
    writes.insert(3u32, Entry { incarnation: 4, value: 30, estimate: true });
    writes.insert(6u32, Entry { incarnation: 0, value: 60, estimate: false });
    let initial = Some(7u64);
    let earlier = read(&writes, &initial, 3);
    assert(writes@.contains_key(1));
    assert(earlier is Value);
    assert(earlier->Value_origin == Origin::Published { writer: 1, incarnation: 2 });
    assert(*earlier->Value_value.unwrap() == 10);
    #[cfg(reject_blockstm_future_writer)]
    assert(earlier->Value_origin == Origin::Published { writer: 6, incarnation: 0 });
    #[cfg(reject_blockstm_wrong_value)]
    assert(*earlier->Value_value.unwrap() == 60);
    #[cfg(reject_blockstm_wrong_incarnation)]
    assert(earlier->Value_origin == Origin::Published { writer: 1, incarnation: 0 });

    let blocked = read(&writes, &initial, 6);
    assert(writes@.contains_key(3));
    assert(blocked == Read::<u64>::Dependency(3));
    #[cfg(reject_blockstm_skip_estimate)]
    assert(blocked is Value);
}

pub fn absent_base_and_tombstone() {
    let mut writes = BTreeMap::new();
    writes.insert(0u32, Entry { incarnation: 9, value: Option::<u64>::None, estimate: false });
    let initial = None;
    let absent = read(&writes, &initial, 0);
    assert(absent is Value);
    assert(absent->Value_origin == Origin::Initial);
    assert(absent->Value_value is None);
    let tombstone = read(&writes, &initial, u32::MAX);
    assert(writes@.contains_key(0));
    assert(tombstone is Value);
    assert(tombstone->Value_origin == Origin::Published { writer: 0, incarnation: 9 });
    assert(tombstone->Value_value is Some);
    assert(*tombstone->Value_value.unwrap() is None);
    #[cfg(reject_blockstm_absence_origin)]
    assert(absent->Value_origin == Origin::Published { writer: 0, incarnation: 9 });
}

} // verus!
