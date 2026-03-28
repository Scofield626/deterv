// Copyright (c) Mysten Labs, Inc.
// SPDX-License-Identifier: Apache-2.0
//! Ghost state for the verification framework.
//!
//! Defines `DepState` — the spec-level abstraction target for the determinism
//! theorem.  Tracks per-object committed versions and completed task set.
use super::types::*;
use vstd::map::Map;
use vstd::prelude::*;
use vstd::set::Set;

verus! {

/// Spec-level ghost state tracking per-object committed versions.
///
/// Used by the refinement/determinism theorem as the abstraction target.
/// In the concurrent path, this state is distributed across per-object
/// `ObjInvariant`s — `DepState` exists only at the spec level for proofs.
pub tracked struct DepState {
    pub ghost head: Map<ObjId, SeqNum>,
    pub ghost completed_tasks: Set<TaskId>,
}

} // verus!
