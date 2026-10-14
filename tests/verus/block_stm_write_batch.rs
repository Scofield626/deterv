#[path = "../../framework/mod.rs"]
mod framework;
#[path = "../../verified_block_stm/mod.rs"]
mod verified_block_stm;

use framework::types::ObjId;
use verified_block_stm::write_batch::prepare;
use vstd::prelude::*;

verus! {

pub fn duplicate_writes_and_obsolete_keys() {
    reveal_with_fuel(verified_block_stm::write_batch::fold, 4);
    let x = ObjId { id: 1 };
    let y = ObjId { id: 2 };
    let previous = vec![(x, 10u64), (y, 20), (y, 30)];
    let writes = vec![(x, 40u64), (x, 50)];
    let (values, obsolete, added) = prepare(&previous, &writes);
    assert(values@.contains_key(1));
    assert(*values@[1] == 50);
    assert(!values@.contains_key(2));
    assert(obsolete@ == set![2u64]);
    assert(!added);
    assert(writes@[0].1 == 40);
    #[cfg(reject_blockstm_first_write)]
    assert(*values@[1] == 40);
    #[cfg(reject_blockstm_keep_obsolete)]
    assert(obsolete@.is_empty());
    #[cfg(reject_blockstm_duplicate_added)]
    assert(added);
}

pub fn additions_tombstones_and_empty_batches() {
    reveal_with_fuel(verified_block_stm::write_batch::fold, 3);
    let x = ObjId { id: 0 };
    let y = ObjId { id: u64::MAX };
    let previous = vec![(x, Some(10u64))];
    let writes = vec![(y, Some(20u64)), (y, None)];
    let (values, obsolete, added) = prepare(&previous, &writes);
    assert(values@.contains_key(u64::MAX));
    assert(*values@[u64::MAX] is None);
    assert(obsolete@ == set![0u64]);
    assert(added);
    #[cfg(reject_blockstm_missing_new_key)]
    assert(!added);
    #[cfg(reject_blockstm_missing_tombstone)]
    assert(!values@.contains_key(u64::MAX));
    let empty = Vec::<(ObjId, Option<u64>)>::new();
    let (values, obsolete, added) = prepare(&previous, &empty);
    assert(values@.is_empty());
    assert(obsolete@ == set![0u64]);
    assert(!added);
    let (values, obsolete, added) = prepare(&empty, &empty);
    assert(values@.is_empty());
    assert(obsolete@.is_empty());
    assert(!added);
}

} // verus!
