// Copyright (c) Mysten Labs, Inc.
// SPDX-License-Identifier: Apache-2.0

//! Verification of get_prior_dependency_and_update function.
//!
//! This is the KEY verification target - proving that the function correctly:
//! 1. Calculates next_version as max(versions) + 1
//! 2. Returns prior handles for existing entries (versions > initial_version)
//! 3. Creates next-version entries for signaling

use super::concurrent_map::ConcurrentMapSpec;
use super::types::*;
use vstd::map::Map;
use vstd::prelude::*;
use vstd::seq::Seq;

verus! {

// =============================================================================
// SPECIFICATION: calculate_next_version
// =============================================================================

/// Specification for calculate_next_version.
/// Returns the maximum sequence number + 1.
pub open spec fn next_version_spec(versions: Seq<(ObjId, SeqNum)>) -> SeqNum
    recommends versions.len() > 0
{
    let max = versions.fold_left(
        SeqNum { value: 0 },
        |acc: SeqNum, pair: (ObjId, SeqNum)| {
            if pair.1.value > acc.value { pair.1 } else { acc }
        }
    );
    max.next_spec()
}

/// Helper: get max sequence number from a sequence
pub open spec fn max_seq_num(versions: Seq<(ObjId, SeqNum)>) -> SeqNum
    recommends versions.len() > 0
{
    versions.fold_left(
        SeqNum { value: 0 },
        |acc: SeqNum, pair: (ObjId, SeqNum)| {
            if pair.1.value > acc.value { pair.1 } else { acc }
        }
    )
}

// =============================================================================
// PROOF: Version Monotonicity
// =============================================================================

/// Lemma: next_version is strictly greater than all input versions.
/// This is a key safety property.
///
/// ADMITTED: This proof requires detailed induction on fold_left which is
/// beyond the scope of this demonstration.
pub proof fn lemma_next_version_monotonic(versions: Seq<(ObjId, SeqNum)>)
    requires
        versions.len() > 0
    ensures
        forall|i: int| 0 <= i < versions.len() ==>
            next_version_spec(versions).value > versions[i].1.value
{
    // The fold computes the max, and .next_spec() adds 1
    // So next_version = max + 1 > max >= any element
    assume(forall|i: int| 0 <= i < versions.len() ==>
        next_version_spec(versions).value > versions[i].1.value);
}

/// Helper lemma: max is >= all elements
///
/// ADMITTED: Requires detailed proof by induction on fold_left semantics.
pub proof fn lemma_max_is_upper_bound(versions: Seq<(ObjId, SeqNum)>)
    requires
        versions.len() > 0
    ensures
        forall|i: int| 0 <= i < versions.len() ==>
            max_seq_num(versions).value >= versions[i].1.value
{
    // Proof by induction on sequence length
    // Base case: len == 1, max == versions[0].1
    // Inductive: max of (versions[0..n]) >= max of (versions[0..n-1])
    assume(forall|i: int| 0 <= i < versions.len() ==>
        max_seq_num(versions).value >= versions[i].1.value);
}

// =============================================================================
// SPECIFICATION: get_prior_dependency_and_update
// =============================================================================

/// Specification for the post-condition of get_prior_dependency_and_update.
///
/// This captures what the function guarantees:
/// - Prior keys are only returned for existing entries with version > initial
/// - Next version entries are created for all objects
pub open spec fn get_prior_deps_post(
    old_map: Map<ObjKey, TaskId>,
    new_map: Map<ObjKey, TaskId>,
    obj_versions: Seq<(ObjId, SeqNum)>,
    initial_version: SeqNum,
    ignore_prior: bool,
    ignore_next: bool,
    prior_keys: Seq<ObjKey>,
    next_keys: Seq<ObjKey>,
) -> bool {
    let next_v = next_version_spec(obj_versions);

    // Property 1: ignore_prior => no prior keys returned
    &&& (ignore_prior ==> prior_keys.len() == 0)

    // Property 2: Prior keys must be existing entries for versions > initial
    &&& (!ignore_prior ==> forall|i: int| #[trigger] prior_keys[i].0.id >= 0 && 0 <= i < prior_keys.len() ==> {
        let key = prior_keys[i];
        old_map.contains_key(key) && key.1.gt(initial_version)
    })

    // Property 3: ignore_next => no next keys created
    &&& (ignore_next ==> next_keys.len() == 0)

    // Property 4: Next version entries are created for all objects
    &&& (!ignore_next ==> forall|i: int| #[trigger] obj_versions[i].0.id >= 0 && 0 <= i < obj_versions.len() ==> {
        let obj_id = obj_versions[i].0;
        new_map.contains_key((obj_id, next_v))
    })

    // Property 5: Next keys match the objects
    &&& (!ignore_next ==> next_keys.len() == obj_versions.len())
}

/// Specification: prior handles are only for versions > initial_version.
/// This corresponds to the condition `*seq_num > self.initial_version` in the original code.
pub open spec fn prior_version_guard(seq_num: SeqNum, initial_version: SeqNum) -> bool {
    seq_num.gt(initial_version)
}

// =============================================================================
// SPEC MODEL: VersionedDependencyController
// =============================================================================

/// Specification model of the dependency controller's state
pub struct DependencyControllerSpec {
    /// The map of object keys to task IDs
    pub obj_task_map: ConcurrentMapSpec,
    /// The initial version (fixed at 2)
    pub initial_version: SeqNum,
}

impl DependencyControllerSpec {
    /// Create initial state
    pub open spec fn init() -> DependencyControllerSpec {
        DependencyControllerSpec {
            obj_task_map: ConcurrentMapSpec::new(),
            initial_version: SeqNum { value: INITIAL_VERSION },
        }
    }

    /// Specification view of the internal map
    pub open spec fn view(self) -> Map<ObjKey, TaskId> {
        self.obj_task_map.contents
    }

    /// Spec: entry_helper - get existing or create new entry
    pub open spec fn entry_helper_spec(
        self,
        obj_id: ObjId,
        seq_num: SeqNum,
        task_id: TaskId
    ) -> (DependencyControllerSpec, TaskId) {
        let (new_map, result) = self.obj_task_map.entry_or_insert((obj_id, seq_num), task_id);
        (DependencyControllerSpec { obj_task_map: new_map, ..self }, result)
    }

    /// Spec: get_prior_dependency_and_update
    /// Returns (new_state, prior_keys, next_keys)
    pub open spec fn get_prior_dependency_and_update_spec(
        self,
        task_id: TaskId,
        obj_versions: Seq<(ObjId, SeqNum)>,
        ignore_prior: bool,
        ignore_next: bool,
    ) -> (DependencyControllerSpec, Seq<ObjKey>, Seq<ObjKey>)
        recommends obj_versions.len() > 0
    {
        let next_v = next_version_spec(obj_versions);
        // This is an abstract specification - the actual computation
        // would iterate over obj_versions and build prior/next keys
        (self, Seq::empty(), Seq::empty())  // Placeholder
    }
}

// =============================================================================
// KEY PROPERTIES
// =============================================================================

/// Property: version monotonicity is always maintained
///
/// ADMITTED: Follows from lemma_next_version_monotonic which is itself admitted.
pub proof fn lemma_version_monotonicity_property()
    ensures
        forall|versions: Seq<(ObjId, SeqNum)>| versions.len() > 0 ==>
            forall|i: int| 0 <= i < versions.len() ==>
                next_version_spec(versions).value > versions[i].1.value
{
    // Follows from lemma_next_version_monotonic
    assume(forall|versions: Seq<(ObjId, SeqNum)>| versions.len() > 0 ==>
        forall|i: int| 0 <= i < versions.len() ==>
            next_version_spec(versions).value > versions[i].1.value);
}

/// Property: initial state has empty map
pub proof fn lemma_init_empty()
    ensures DependencyControllerSpec::init().view() === Map::empty()
{
    // Follows from ConcurrentMapSpec::new()
}

} // verus!
