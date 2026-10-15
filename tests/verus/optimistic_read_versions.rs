//! A read matches only the version it observed, including repeated reads of one object.
#[path = "../../framework/mod.rs"]
pub mod framework;
#[path = "../../verified_optimistic_rt/validation.rs"]
mod validation;

use framework::types::{ObjId, SeqNum, INITIAL_VERSION};
use validation::reads_match;
use vstd::prelude::*;

verus! {

proof fn stale_read(x: ObjId) {
    let current = imap![x => SeqNum { value: (INITIAL_VERSION + 1) as u64 }];
    let stale = seq![(x, INITIAL_VERSION)];
    assert(stale[0].1 != framework::spec::versions::head_version(current, stale[0].0).value);
    assert(!reads_match(stale, current));
    assert(reads_match(seq![(x, (INITIAL_VERSION + 1) as u64)], current));
}

// An absent object keeps its initial version until a commit accesses it.
proof fn absent_read(x: ObjId) {
    assert(reads_match(seq![(x, INITIAL_VERSION)], IMap::empty()));
}

// A later current read must not hide an earlier stale read of the same object.
proof fn repeated_read_keeps_earlier_version(x: ObjId) {
    let current = imap![x => SeqNum { value: (INITIAL_VERSION + 1) as u64 }];
    let reads = seq![(x, INITIAL_VERSION), (x, (INITIAL_VERSION + 1) as u64)];
    assert(reads[0].1 != framework::spec::versions::head_version(current, reads[0].0).value);
    assert(!reads_match(reads, current));
}

} // verus!
