#[path = "../../framework/mod.rs"]
pub mod framework;
#[path = "../../verified_optimistic_rt/phase.rs"]
mod phase;
#[path = "../../verified_optimistic_rt/speculation.rs"]
mod speculation;
#[path = "../../verified_rt/mod.rs"]
pub mod verified_rt;

use framework::permissions::PermitList;
use framework::spec::sequential::{sequential_execution, Transaction};
use framework::types::{ObjId, SeqNum, INITIAL_VERSION};
use speculation::Execution;
use vstd::prelude::*;

verus! {

broadcast use {vstd::seq::group_seq_lemmas, vstd::seq_lib::group_seq_properties};
// Current permits for x and y cannot validate an earlier read of x followed by a write to y.

proof fn stale_read_with_current_permits(
    execution: Execution<(), u64, ()>,
    permits: PermitList,
    x: ObjId,
    y: ObjId,
)
    requires
        x != y,
        execution.log_prefix_len() == 0,
        execution.reads() == set![x.id],
        execution.writes() == seq![(y, 1u64)],
        permits.versions()
            == imap![
            x => SeqNum { value: (INITIAL_VERSION + 1) as u64 },
            y => SeqNum { value: INITIAL_VERSION },
        ],
{
    let log = seq![Transaction { task_id: 0, access_set: iset![x] }];
    assert(execution.reads().contains(x.id));
    assert(!execution.reads_match_permits(log, permits));
}

// A retry observes the same prefix as the current permits, including after a read-only commit.
proof fn retry_with_matching_read_version(
    execution: Execution<(), u64, ()>,
    permits: PermitList,
    x: ObjId,
)
    requires
        execution.log_prefix_len() == 1,
        execution.reads() == set![x.id],
        permits.versions() == imap![x => SeqNum { value: (INITIAL_VERSION + 1) as u64 }],
{
    let log = seq![Transaction { task_id: 0, access_set: iset![x] }];
    reveal_with_fuel(sequential_execution, 2);
    assert(execution.reads_match_permits(log, permits));
}

// A write permit cannot replace a missing read permit.
proof fn missing_read_permit(execution: Execution<(), u64, ()>, permits: PermitList, x: ObjId)
    requires
        execution.log_prefix_len() == 0,
        execution.reads().contains(x.id),
        !permits.versions().contains_key(x),
{
    assert(!execution.reads_match_permits(Seq::empty(), permits));
}

// Blind writes have no observed read versions, even when their write permits have advanced.
proof fn no_reads_to_validate(
    execution: Execution<(), u64, ()>,
    permits: PermitList,
    log: Seq<Transaction>,
)
    requires
        execution.log_prefix_len() == 0,
        execution.reads().is_empty(),
{
    assert(execution.reads_match_permits(log, permits));
}

} // verus!
