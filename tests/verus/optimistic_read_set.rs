//! A read is stale exactly when a commit in this epoch wrote its object, including repeated reads.
#[path = "../../framework/mod.rs"]
pub mod framework;
#[path = "../../verified_optimistic_rt/validation.rs"]
mod validation;

use framework::types::ObjId;
use validation::reads_unwritten;
use vstd::prelude::*;

verus! {

proof fn written_read(x: ObjId, value: u64) {
    let reads = seq![x];
    assert(reads[0] == x);
    assert(!reads_unwritten(reads, imap![x => value]));
}

// An absent object, or one that no commit wrote, keeps its read valid.
proof fn unwritten_read(x: ObjId, y: ObjId, value: u64)
    requires
        x != y,
{
    assert(reads_unwritten(seq![x], IMap::<ObjId, u64>::empty()));
    assert(reads_unwritten(seq![x], imap![y => value]));
}

// One stale read invalidates the whole read set.
proof fn one_stale_read(x: ObjId, y: ObjId, value: u64)
    requires
        x != y,
{
    assert(!reads_unwritten(seq![y, x], imap![x => value]));
}

} // verus!
