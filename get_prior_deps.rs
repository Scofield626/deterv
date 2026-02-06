// Copyright (c) Mysten Labs, Inc.
// SPDX-License-Identifier: Apache-2.0
//! Verification of get_prior_dependency_and_update function.
//!
//! This is the KEY verification target - proving that the function correctly:
//! 1. Calculates next_version as max(versions) + 1
//! 2. Returns prior handles for existing entries (versions > initial_version)
//! 3. Creates next-version entries for signaling
use super::concurrent_map::{
    lemma_entry_or_insert_contains, lemma_entry_or_insert_monotonic, ConcurrentMapSpec,
};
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
    recommends
        versions.len() > 0,
        max_seq_num(versions).value < u64::MAX  // Overflow guard
        ,
{
    max_seq_num(versions).next_spec()
}

/// Helper: get max sequence number from a sequence
pub open spec fn max_seq_num(versions: Seq<(ObjId, SeqNum)>) -> SeqNum
    recommends
        versions.len() > 0,
    decreases versions.len(),
{
    if versions.len() <= 1 {
        if versions.len() == 0 {
            SeqNum { value: 0 }
        } else {
            versions[0].1
        }
    } else {
        let rest_max = max_seq_num(versions.drop_first());
        if versions[0].1.value > rest_max.value {
            versions[0].1
        } else {
            rest_max
        }
    }
}

// =============================================================================
// PROOF: Version Monotonicity
// =============================================================================
/// Helper lemma: max_seq_num is >= all elements
/// Proved by induction on the sequence length
pub proof fn lemma_max_is_upper_bound(versions: Seq<(ObjId, SeqNum)>)
    requires
        versions.len() > 0,
    ensures
        forall|i: int|
            0 <= i < versions.len() ==> max_seq_num(versions).value
                >= #[trigger] versions[i].1.value,
    decreases versions.len(),
{
    if versions.len() == 1 {
        // Base case: single element, max is the element itself
        assert(max_seq_num(versions) == versions[0].1);
        assert(versions[0].1.value >= versions[0].1.value);
    } else {
        // Inductive case: versions.len() > 1
        let rest = versions.drop_first();

        // Recursive call on rest
        lemma_max_is_upper_bound(rest);

        let rest_max = max_seq_num(rest);
        let first_val = versions[0].1;
        let result = if first_val.value > rest_max.value {
            first_val
        } else {
            rest_max
        };

        assert(max_seq_num(versions) == result);

        // First element: result >= first element
        assert(result.value >= first_val.value);

        // Rest elements: use inductive hypothesis
        // For all i in rest, rest_max >= rest[i].1, and result >= rest_max
        assert forall|i: int| 1 <= i < versions.len() implies result.value
            >= #[trigger] versions[i].1.value by {
            // versions[i] == rest[i-1]
            assert(versions[i] == rest[i - 1]);
            // By IH: rest_max >= rest[i-1].1
            assert(rest_max.value >= rest[i - 1].1.value);
            // result >= rest_max
            assert(result.value >= rest_max.value);
        }
    }
}

/// Helper lemma: if every input sequence number is below `u64::MAX`,
/// then `max_seq_num` is also below `u64::MAX`.
pub proof fn lemma_max_seq_num_lt_u64_max(versions: Seq<(ObjId, SeqNum)>)
    requires
        versions.len() > 0,
        forall|i: int| 0 <= i < versions.len() ==> versions[i].1.value < u64::MAX,
    ensures
        max_seq_num(versions).value < u64::MAX,
    decreases versions.len(),
{
    if versions.len() == 1 {
        assert(max_seq_num(versions) == versions[0].1);
        assert(0 <= 0 < versions.len());
        assert(versions[0].1.value < u64::MAX);
    } else {
        let rest = versions.drop_first();
        assert(rest.len() == versions.len() - 1);
        assert(rest.len() > 0);

        assert forall|i: int| 0 <= i < rest.len() implies rest[i].1.value < u64::MAX by {
            assert(0 <= i + 1 < versions.len());
            assert(rest[i] == versions[i + 1]);
            assert(versions[i + 1].1.value < u64::MAX);
        }
        lemma_max_seq_num_lt_u64_max(rest);

        let rest_max = max_seq_num(rest);
        let first_val = versions[0].1;
        let result = if first_val.value > rest_max.value {
            first_val
        } else {
            rest_max
        };

        assert(0 <= 0 < versions.len());
        assert(first_val.value < u64::MAX);
        assert(rest_max.value < u64::MAX);
        assert(max_seq_num(versions) == result);

        if first_val.value > rest_max.value {
            assert(result == first_val);
        } else {
            assert(result == rest_max);
        }
    }
}

/// Helper: next_spec returns value + 1
/// This is a simple unfolding of the definition for proof automation
pub proof fn lemma_next_spec_adds_one(s: SeqNum)
    requires
        s.value < u64::MAX,
    ensures
        s.next_spec().value == s.value + 1,
{
    // Follows directly from the definition of next_spec
}

/// Lemma: next_version is strictly greater than all input versions.
/// This is a key safety property.
pub proof fn lemma_next_version_monotonic(versions: Seq<(ObjId, SeqNum)>)
    requires
        versions.len() > 0,
        max_seq_num(versions).value < u64::MAX  // Added to ensure next_spec is valid
        ,
    ensures
        forall|i: int|
            0 <= i < versions.len() ==> next_version_spec(versions).value
                > #[trigger] versions[i].1.value,
{
    lemma_max_is_upper_bound(versions);

    let max = max_seq_num(versions);
    lemma_next_spec_adds_one(max);

    // Now we have: next_version_spec(versions).value == max.value + 1
    // And: for all i, max.value >= versions[i].1.value

    assert forall|i: int| 0 <= i < versions.len() implies next_version_spec(versions).value
        > #[trigger] versions[i].1.value by {
        assert(max.value >= versions[i].1.value);
        // max.value + 1 > versions[i].1.value follows from max.value >= versions[i].1.value
    }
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
    &&& (ignore_prior ==> prior_keys.len()
        == 0)
    // Property 2: Prior keys must be existing entries for versions > initial
    &&& (!ignore_prior ==> forall|i: int| #[trigger]
        prior_keys[i].0.id >= 0 && 0 <= i < prior_keys.len() ==> {
            let key = prior_keys[i];
            old_map.contains_key(key) && key.1.gt(initial_version)
        })
    // Property 3: ignore_next => no next keys created
    &&& (ignore_next ==> next_keys.len()
        == 0)
    // Property 4: Next version entries are created for all objects
    &&& (!ignore_next ==> forall|i: int| #[trigger]
        obj_versions[i].0.id >= 0 && 0 <= i < obj_versions.len() ==> {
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
    pub open spec fn entry_helper_spec(self, obj_id: ObjId, seq_num: SeqNum, task_id: TaskId) -> (
        DependencyControllerSpec,
        TaskId,
    ) {
        let (new_map, result) = self.obj_task_map.entry_or_insert((obj_id, seq_num), task_id);
        (DependencyControllerSpec { obj_task_map: new_map, ..self }, result)
    }

    /// Build prior keys: for each obj_version, lookup existing entry key
    pub open spec fn build_prior_keys(
        map: Map<ObjKey, TaskId>,
        obj_versions: Seq<(ObjId, SeqNum)>,
        initial_version: SeqNum,
    ) -> Seq<ObjKey>
        decreases obj_versions.len(),
    {
        if obj_versions.len() == 0 {
            Seq::empty()
        } else {
            let (obj_id, seq_num) = obj_versions[0];
            let key = (obj_id, seq_num);
            let rest = Self::build_prior_keys(map, obj_versions.drop_first(), initial_version);
            if map.contains_key(key) && seq_num.gt(initial_version) {
                Seq::empty().push(key).add(rest)
            } else {
                rest
            }
        }
    }

    /// Build next keys: create (obj_id, next_version) for each object
    pub open spec fn build_next_keys(
        obj_versions: Seq<(ObjId, SeqNum)>,
        next_version: SeqNum,
    ) -> Seq<ObjKey>
        decreases obj_versions.len(),
    {
        if obj_versions.len() == 0 {
            Seq::empty()
        } else {
            let obj_id = obj_versions[0].0;
            Seq::empty().push((obj_id, next_version)).add(
                Self::build_next_keys(obj_versions.drop_first(), next_version),
            )
        }
    }

    /// Apply map updates for next version entries
    pub open spec fn apply_next_updates(
        map: ConcurrentMapSpec,
        next_keys: Seq<ObjKey>,
        task_id: TaskId,
    ) -> ConcurrentMapSpec
        decreases next_keys.len(),
    {
        if next_keys.len() == 0 {
            map
        } else {
            let key = next_keys[0];
            let (new_map, _) = map.entry_or_insert(key, task_id);
            Self::apply_next_updates(new_map, next_keys.drop_first(), task_id)
        }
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
        recommends
            obj_versions.len() > 0,
    {
        let next_v = next_version_spec(obj_versions);

        // Build prior keys (if not ignored)
        let prior_keys = if ignore_prior {
            Seq::empty()
        } else {
            Self::build_prior_keys(self.obj_task_map.contents, obj_versions, self.initial_version)
        };

        // Build next keys (if not ignored)
        let next_keys = if ignore_next {
            Seq::empty()
        } else {
            Self::build_next_keys(obj_versions, next_v)
        };

        // Update map with next version entries
        let new_map = if ignore_next {
            self.obj_task_map
        } else {
            Self::apply_next_updates(self.obj_task_map, next_keys, task_id)
        };

        (DependencyControllerSpec { obj_task_map: new_map, ..self }, prior_keys, next_keys)
    }
}

// =============================================================================
// KEY PROPERTIES
// =============================================================================
/// Property: version monotonicity is always maintained (assuming no overflow)
///
/// Note: Requires max version < u64::MAX for next_spec() to be well-defined.
/// This is a practical assumption since sequences would need to have u64::MAX elements
/// for this to fail.
pub proof fn lemma_version_monotonicity_property()
    ensures
        forall|versions: Seq<(ObjId, SeqNum)>|
            (versions.len() > 0 && max_seq_num(versions).value < u64::MAX) ==> (forall|i: int|
                0 <= i < versions.len() ==> next_version_spec(versions).value
                    > versions[i].1.value),
{
    // For any versions satisfying the precondition, call lemma_next_version_monotonic
    assert forall|versions: Seq<(ObjId, SeqNum)>, i: int|
        (versions.len() > 0 && max_seq_num(versions).value < u64::MAX && 0 <= i
            < versions.len()) implies next_version_spec(versions).value > versions[i].1.value by {
        if versions.len() > 0 && max_seq_num(versions).value < u64::MAX {
            lemma_next_version_monotonic(versions);
        }
    }
}

// =============================================================================
// INDUCTIVE PROOFS FOR SPEC HELPERS
// =============================================================================
/// Proved by induction: build_prior_keys only contains keys that exist in map and have version > initial
proof fn lemma_build_prior_keys_properties(
    map: Map<ObjKey, TaskId>,
    obj_versions: Seq<(ObjId, SeqNum)>,
    initial_version: SeqNum,
)
    ensures
        forall|i: int|
            0 <= i < DependencyControllerSpec::build_prior_keys(
                map,
                obj_versions,
                initial_version,
            ).len() ==> {
                let key = #[trigger] DependencyControllerSpec::build_prior_keys(
                    map,
                    obj_versions,
                    initial_version,
                )[i];
                map.contains_key(key) && key.1.gt(initial_version)
            },
    decreases obj_versions.len(),
{
    if obj_versions.len() == 0 {
        // Base case: empty result, nothing to prove
        assert(DependencyControllerSpec::build_prior_keys(map, obj_versions, initial_version).len()
            == 0);
    } else {
        // Inductive case
        let (obj_id, seq_num) = obj_versions[0];
        let key = (obj_id, seq_num);
        let rest_versions = obj_versions.drop_first();
        let rest = DependencyControllerSpec::build_prior_keys(map, rest_versions, initial_version);

        // Recursive call gives us IH for rest
        lemma_build_prior_keys_properties(map, rest_versions, initial_version);

        let result = DependencyControllerSpec::build_prior_keys(map, obj_versions, initial_version);

        if map.contains_key(key) && seq_num.gt(initial_version) {
            // Result = [key] ++ rest
            assert(result == Seq::empty().push(key).add(rest));

            // For i = 0: key is in map and version > initial (by condition)
            // For i > 0: use IH
            assert forall|i: int| 0 <= i < result.len() implies {
                let k = #[trigger] result[i];
                map.contains_key(k) && k.1.gt(initial_version)
            } by {
                if i == 0 {
                    assert(result[0] == key);
                    assert(map.contains_key(key) && seq_num.gt(initial_version));
                } else {
                    // result[i] == rest[i-1], use IH
                    assert(result[i] == rest[i - 1]);
                }
            }
        } else {
            // Result == rest, use IH directly
            assert(result == rest);
        }
    }
}

/// Proved by induction: build_next_keys has same length and maps obj_id to next_version
proof fn lemma_build_next_keys_properties(obj_versions: Seq<(ObjId, SeqNum)>, next_version: SeqNum)
    ensures
        DependencyControllerSpec::build_next_keys(obj_versions, next_version).len()
            == obj_versions.len(),
        forall|i: int|
            0 <= i < obj_versions.len() ==> (#[trigger] DependencyControllerSpec::build_next_keys(
                obj_versions,
                next_version,
            )[i] == (obj_versions[i].0, next_version)),
    decreases obj_versions.len(),
{
    if obj_versions.len() == 0 {
        // Base case: empty sequence returns empty sequence
        assert(DependencyControllerSpec::build_next_keys(obj_versions, next_version) == Seq::<
            ObjKey,
        >::empty());
    } else {
        // Inductive case
        let rest = obj_versions.drop_first();

        // Recursive call on rest
        lemma_build_next_keys_properties(rest, next_version);

        let first_key = (obj_versions[0].0, next_version);
        let rest_keys = DependencyControllerSpec::build_next_keys(rest, next_version);
        let result = Seq::empty().push(first_key).add(rest_keys);

        assert(DependencyControllerSpec::build_next_keys(obj_versions, next_version) == result);

        // Length property: 1 + rest.len() == obj_versions.len()
        assert(result.len() == 1 + rest_keys.len());
        assert(rest_keys.len() == rest.len());
        assert(rest.len() == obj_versions.len() - 1);

        // Indexing property for first element
        assert(result[0] == first_key);
        assert(first_key == (obj_versions[0].0, next_version));

        // Indexing property for rest elements
        assert forall|i: int| 1 <= i < obj_versions.len() implies #[trigger] result[i] == (
            obj_versions[i].0,
            next_version,
        ) by {
            // result[i] == rest_keys[i-1] for i >= 1
            assert(result[i] == rest_keys[i - 1]);
            // obj_versions[i] == rest[i-1]
            assert(obj_versions[i] == rest[i - 1]);
            // By IH: rest_keys[i-1] == (rest[i-1].0, next_version)
            assert(rest_keys[i - 1] == (rest[i - 1].0, next_version));
        }
    }
}

/// Proved by induction: apply_next_updates results in all next_keys being present
proof fn lemma_apply_next_updates_properties(
    map: ConcurrentMapSpec,
    next_keys: Seq<ObjKey>,
    task_id: TaskId,
)
    ensures
        forall|i: int|
            0 <= i < next_keys.len() ==> DependencyControllerSpec::apply_next_updates(
                map,
                next_keys,
                task_id,
            ).contains_key(#[trigger] next_keys[i]),
    decreases next_keys.len(),
{
    if next_keys.len() == 0 {
        // Base case: no keys to prove about
    } else {
        // Inductive case
        let key = next_keys[0];
        let (new_map, _) = map.entry_or_insert(key, task_id);
        let rest = next_keys.drop_first();

        // Recursive call: proves that rest keys are in the final result
        lemma_apply_next_updates_properties(new_map, rest, task_id);

        let result = DependencyControllerSpec::apply_next_updates(map, next_keys, task_id);
        let rest_result = DependencyControllerSpec::apply_next_updates(new_map, rest, task_id);

        assert(result == rest_result);

        // First key: entry_or_insert ensures key is in new_map
        // Then subsequent operations preserve it
        lemma_entry_or_insert_contains(map, key, task_id);
        assert(new_map.contains_key(key));

        // Need to show key is still in rest_result
        // This follows from entry_or_insert monotonicity through the recursion
        // Each subsequent entry_or_insert preserves existing keys

        // For i = 0: result.contains_key(next_keys[0])
        // For i > 0: use IH: rest_result.contains_key(rest[i-1]) = rest_result.contains_key(next_keys[i])

        assert forall|i: int| 0 <= i < next_keys.len() implies result.contains_key(
            #[trigger] next_keys[i],
        ) by {
            if i == 0 {
                // First key was inserted and preserved
                lemma_apply_updates_preserves_key(new_map, rest, task_id, key);
            } else {
                // By IH: rest_result.contains_key(rest[i-1])
                assert(next_keys[i] == rest[i - 1]);
            }
        }
    }
}

/// Helper: apply_next_updates preserves existing keys
proof fn lemma_apply_updates_preserves_key(
    map: ConcurrentMapSpec,
    next_keys: Seq<ObjKey>,
    task_id: TaskId,
    key: ObjKey,
)
    requires
        map.contains_key(key),
    ensures
        DependencyControllerSpec::apply_next_updates(map, next_keys, task_id).contains_key(key),
    decreases next_keys.len(),
{
    if next_keys.len() == 0 {
        // Base case: result == map, so key is still present
    } else {
        let first_key = next_keys[0];
        let (new_map, _) = map.entry_or_insert(first_key, task_id);
        let rest = next_keys.drop_first();

        // entry_or_insert preserves existing keys
        lemma_entry_or_insert_monotonic(map, first_key, task_id);
        assert(new_map.contains_key(key));

        // Recursive call
        lemma_apply_updates_preserves_key(new_map, rest, task_id, key);
    }
}

/// Lemma: get_prior_dependency_and_update_spec satisfies get_prior_deps_post
pub proof fn lemma_get_prior_deps_satisfies_post(
    state: DependencyControllerSpec,
    task_id: TaskId,
    obj_versions: Seq<(ObjId, SeqNum)>,
    ignore_prior: bool,
    ignore_next: bool,
)
    requires
        obj_versions.len() > 0,
    ensures
        ({
            let (new_state, prior_keys, next_keys) = state.get_prior_dependency_and_update_spec(
                task_id,
                obj_versions,
                ignore_prior,
                ignore_next,
            );
            get_prior_deps_post(
                state.view(),
                new_state.view(),
                obj_versions,
                state.initial_version,
                ignore_prior,
                ignore_next,
                prior_keys,
                next_keys,
            )
        }),
{
    let next_v = next_version_spec(obj_versions);
    let (new_state, prior_keys, next_keys) = state.get_prior_dependency_and_update_spec(
        task_id,
        obj_versions,
        ignore_prior,
        ignore_next,
    );

    if !ignore_prior {
        lemma_build_prior_keys_properties(
            state.obj_task_map.contents,
            obj_versions,
            state.initial_version,
        );
    }
    if !ignore_next {
        lemma_build_next_keys_properties(obj_versions, next_v);
        lemma_apply_next_updates_properties(state.obj_task_map, next_keys, task_id);

        // Property 4: For each obj_versions[i], the corresponding next key is in the map
        // From lemma_build_next_keys_properties: next_keys[i] == (obj_versions[i].0, next_v)
        // From lemma_apply_next_updates_properties: new_map.contains_key(next_keys[i])
        // Therefore: new_map.contains_key((obj_versions[i].0, next_v))

        assert forall|i: int|
            #![auto]
            obj_versions[i].0.id >= 0 && 0 <= i
                < obj_versions.len() implies new_state.view().contains_key(
            (obj_versions[i].0, next_v),
        ) by {
            // By lemma_build_next_keys_properties: next_keys[i] == (obj_versions[i].0, next_v)
            assert(next_keys[i] == (obj_versions[i].0, next_v));
            // By lemma_apply_next_updates_properties: result map contains next_keys[i]
            // The apply_next_updates result is new_state.obj_task_map
            assert(new_state.obj_task_map.contains_key(next_keys[i]));
        }
    }
}

} // verus!
