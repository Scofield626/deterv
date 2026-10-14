//! Observed versions cannot be replaced with current permits or a later repeated read.
#[path = "../../framework/mod.rs"]
pub mod framework;
#[path = "../../verified_optimistic_rt/speculation.rs"]
mod speculation;
#[path = "../../verified_optimistic_rt/store.rs"]
mod store;
#[path = "../../verified_rt/mod.rs"]
pub mod verified_rt;

use framework::permissions::PermitList;
use framework::types::{ObjId, SeqNum, INITIAL_VERSION};
use speculation::Execution;
use vstd::prelude::*;

verus! {

spec fn objects(keys: Set<u64>) -> ISet<ObjId> {
    ISet::new(|o: ObjId| keys.contains(o.id))
}

proof fn stale_read_with_current_permits(
    execution: Execution<(), u64, ()>,
    permits: PermitList,
    x: ObjId,
)
    requires
        execution.reads().len() == 1,
        execution.reads()[0].object() == x,
        execution.reads()[0].version().value == INITIAL_VERSION,
        permits.versions() == imap![x => SeqNum { value: (INITIAL_VERSION + 1) as u64 }],
{
    assert(!execution.reads_match_permits(permits));
}

proof fn retry_with_matching_read_version(
    execution: Execution<(), u64, ()>,
    permits: PermitList,
    x: ObjId,
)
    requires
        execution.reads().len() == 1,
        execution.reads()[0].object() == x,
        execution.reads()[0].version().value == INITIAL_VERSION + 1,
        permits.versions() == imap![x => SeqNum { value: (INITIAL_VERSION + 1) as u64 }],
{
    assert(execution.reads_match_permits(permits));
}

proof fn missing_read_permit(execution: Execution<(), u64, ()>, permits: PermitList, x: ObjId)
    requires
        execution.reads().len() == 1,
        execution.reads()[0].object() == x,
        !permits.versions().contains_key(x),
{
    assert(!execution.reads_match_permits(permits));
}

proof fn no_reads_to_validate(execution: Execution<(), u64, ()>, permits: PermitList)
    requires
        execution.reads().len() == 0,
{
    assert(execution.reads_match_permits(permits));
}

// A later current read must not hide an earlier stale read of the same object.
proof fn repeated_read_keeps_earlier_version(
    execution: Execution<(), u64, ()>,
    permits: PermitList,
    x: ObjId,
)
    requires
        execution.reads().len() == 2,
        execution.reads()[0].object() == x,
        execution.reads()[1].object() == x,
        execution.reads()[0].version().value == INITIAL_VERSION,
        execution.reads()[1].version().value == INITIAL_VERSION + 1,
        permits.versions() == imap![x => SeqNum { value: (INITIAL_VERSION + 1) as u64 }],
{
    assert(!execution.reads_match_permits(permits));
}

} // verus!
