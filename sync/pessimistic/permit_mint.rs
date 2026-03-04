// Copyright (c) Mysten Labs, Inc.
// SPDX-License-Identifier: Apache-2.0
//! Trusted permit construction (external boundary).
//!
//! In a pessimistic scheduler, the scheduler knows the task's write set and
//! dependency versions at scheduling time.  `mint_permit` constructs a
//! `Permit` ghost token with an `external_body` — the caller is trusted to
//! supply correct values.
use crate::framework::ghost_state::Permit;
use crate::framework::types::*;
use vstd::map::Map;
use vstd::prelude::*;
use vstd::set::Set;

verus! {

/// Trusted: construct a Permit with the given task_id, write_set, and deps.
///
/// This is the only trusted operation in the permit lifecycle.
/// The runtime scheduler is responsible for passing correct values.
#[verifier::external_body]
pub proof fn mint_permit(
    task_id: TaskId,
    write_set: Set<ObjId>,
    deps: Map<ObjId, SeqNum>,
) -> (tracked permit: Permit)
    ensures
        permit.task_id == task_id,
        permit.writes == write_set,
        permit.deps == deps,
{
    unimplemented!()
}

} // verus!
