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
    let initial = SeqNum { value: INITIAL_VERSION };
    let current = imap![x => initial.next_spec()];
    let stale = seq![(x, initial)];
    assert(stale[0].1 != framework::spec::versions::head_version(current, stale[0].0));
    assert(!reads_match(stale, current));
    assert(reads_match(seq![(x, initial.next_spec())], current));
}

// An absent object keeps its initial version until a commit accesses it.
proof fn absent_read(x: ObjId) {
    assert(reads_match(seq![(x, SeqNum { value: INITIAL_VERSION })], IMap::empty()));
}

// A later current read must not hide an earlier stale read of the same object.
proof fn repeated_read_keeps_earlier_version(x: ObjId) {
    let initial = SeqNum { value: INITIAL_VERSION };
    let current = imap![x => initial.next_spec()];
    let reads = seq![(x, initial), (x, initial.next_spec())];
    assert(reads[0].1 != framework::spec::versions::head_version(current, reads[0].0));
    assert(!reads_match(reads, current));
}

} // verus!
