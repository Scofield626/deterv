// Copyright (c) Mysten Labs, Inc.
// SPDX-License-Identifier: Apache-2.0
//! Value-execution reference model (the *value* half of the refinement).
//!
//! The version model (`sequential_model.rs` / `refinement.rs`) says *when* an
//! object advances; this module says *what* value it holds at each version.
//! It is purely additive: it does not touch `ExecutionState`, `DepState`, or
//! the refinement proof. The two layers share one notion of task behavior
//! through [`task_fn`], so determinism is defined in exactly one place.
//!
//! Generic over an abstract value type `V` — the framework never fixes a
//! concrete value representation. Downstream phases instantiate `V` with the
//! `View` of the store's value type.
use super::boundary::{advance_head, head_version};
use super::types::*;
use vstd::map::{group_map_axioms, Map};
use vstd::prelude::*;
use vstd::seq::Seq;
use vstd::set::Set;

verus! {

/// A value-level transaction: which task ran and which objects it read.
///
/// Its *writes* are not stored — they are produced by [`task_fn`] applied to
/// the values it read, so a task's effect is a pure function of its inputs.
pub struct ValueTxn {
    pub task_id: TaskId,
    pub read_set: Set<ObjId>,
}

/// Deterministic task behavior: the values a task writes as a function of the
/// values it read. Determinism is inherent — `task_fn` *is* a mathematical
/// function, so equal inputs yield equal outputs. This is the single shared
/// definition of "what a task does"; the version model's `write_set` must equal
/// `task_fn(..).dom()` (see [`value_txn_matches_write_set`]).
pub uninterp spec fn task_fn<V>(t: TaskId, reads: Map<ObjId, V>) -> Map<ObjId, V>;

/// Per-object value snapshot paired with the version each object has reached.
pub struct ValueState<V> {
    pub object_values: Map<ObjId, V>,
    pub object_versions: Map<ObjId, SeqNum>,
}

impl<V> ValueState<V> {
    /// Initial state: no objects, no versions.
    pub open spec fn init() -> ValueState<V> {
        ValueState { object_values: Map::empty(), object_versions: Map::empty() }
    }

    /// Current version of `o` (INITIAL_VERSION if never written).
    pub open spec fn get_version(self, o: ObjId) -> SeqNum {
        head_version(self.object_versions, o)
    }
}

/// The values a transaction observes from a state: each read object mapped to
/// its current value.
pub open spec fn reads_of<V>(state: ValueState<V>, read_set: Set<ObjId>) -> Map<ObjId, V> {
    Map::new(|o: ObjId| read_set.contains(o), |o: ObjId| state.object_values[o])
}

/// The values a transaction writes, given the pre-state.
pub open spec fn writes_of<V>(state: ValueState<V>, txn: ValueTxn) -> Map<ObjId, V> {
    task_fn(txn.task_id, reads_of(state, txn.read_set))
}

/// Execute one value transaction: install its writes and advance the versions
/// of exactly the written objects. Version advancement uses the same
/// `advance_head` as the version model, over `task_fn(..).dom()`.
pub open spec fn value_step<V>(state: ValueState<V>, txn: ValueTxn) -> ValueState<V> {
    let writes = writes_of(state, txn);
    ValueState {
        object_values: state.object_values.union_prefer_right(writes),
        object_versions: advance_head(state.object_versions, writes.dom()),
    }
}

/// Execute every value transaction in log order.
pub open spec fn value_execution<V>(log: Seq<ValueTxn>) -> ValueState<V>
    decreases log.len(),
{
    if log.len() == 0 {
        ValueState::<V>::init()
    } else {
        value_step(value_execution::<V>(log.drop_last()), log.last())
    }
}

/// Unfold `value_execution` over a prefix (parallel to
/// `lemma_sequential_execution_take_step`).
pub proof fn lemma_value_execution_take_step<V>(log: Seq<ValueTxn>, n: int)
    requires
        0 <= n < log.len(),
    ensures
        value_execution::<V>(log.take((n + 1) as int)) == value_step(
            value_execution::<V>(log.take(n as int)),
            log[n],
        ),
{
    let prefix = log.take((n + 1) as int);
    assert(prefix.len() == n + 1);
    assert(prefix.last() == log[n]);
    assert(prefix.drop_last() =~= log.take(n as int));
}

/// Reference value of object `o` once it has reached version `v`.
///
/// Defined by scanning the log from the end for the unique writer of `o` that
/// produced version `v`: every write to `o` increments its version by one, so
/// exactly one prefix-ending write yields `v`. If `o` is never written (it
/// stays at `INITIAL_VERSION`), the value is unconstrained.
pub open spec fn ref_val<V>(log: Seq<ValueTxn>, o: ObjId, v: SeqNum) -> V
    decreases log.len(),
{
    if log.len() == 0 {
        arbitrary_value::<V>()
    } else {
        let prefix = log.drop_last();
        let writes = writes_of(value_execution::<V>(prefix), log.last());
        if writes.dom().contains(o) && value_execution::<V>(log).get_version(o) == v {
            writes[o]
        } else {
            ref_val::<V>(prefix, o, v)
        }
    }
}

/// An unconstrained value, used when no reference value is defined.
pub uninterp spec fn arbitrary_value<V>() -> V;

// ===========================================================================
// SHARING WITH THE VERSION MODEL
// ===========================================================================
/// A value transaction matches a version-model `write_set` when the objects it
/// writes are exactly that set, evaluated against the given pre-state.
///
/// Under this predicate, `value_step` advances precisely the same objects the
/// version model's `sequential_step` advances, so the two layers agree on *when*
/// versions move — they differ only in additionally tracking *what* is stored.
pub open spec fn value_txn_matches_write_set<V>(
    state: ValueState<V>,
    txn: ValueTxn,
    write_set: Set<ObjId>,
) -> bool {
    writes_of(state, txn).dom() == write_set
}

/// When a value transaction matches a `write_set`, `value_step`'s version map is
/// exactly `advance_head` over that `write_set` — the version model's update.
pub proof fn lemma_value_step_versions_match_write_set<V>(
    state: ValueState<V>,
    txn: ValueTxn,
    write_set: Set<ObjId>,
)
    requires
        value_txn_matches_write_set(state, txn, write_set),
    ensures
        value_step(state, txn).object_versions == advance_head(state.object_versions, write_set),
{
}

// ===========================================================================
// REF_VAL AGREES WITH VALUE_EXECUTION
// ===========================================================================
/// `ref_val` at an object's *current* version returns the value the execution
/// actually holds for it. This is the value-side analogue of
/// `per_object_version_correct`: the reference value at the reached version is
/// the stored value.
pub proof fn lemma_ref_val_matches_value_execution<V>(log: Seq<ValueTxn>, o: ObjId)
    requires
        value_execution::<V>(log).object_values.contains_key(o),
    ensures
        ref_val::<V>(log, o, value_execution::<V>(log).get_version(o)) == value_execution::<V>(
            log,
        ).object_values[o],
    decreases log.len(),
{
    broadcast use group_map_axioms;

    let state = value_execution::<V>(log);
    let v = state.get_version(o);
    // log is non-empty: object_values is non-empty only after a step.
    let prefix = log.drop_last();
    let prefix_state = value_execution::<V>(prefix);
    let writes = writes_of(prefix_state, log.last());

    if writes.dom().contains(o) {
        // Last transaction wrote `o`; it produced this exact version and value.
        assert(state.object_values[o] == writes[o]);
        assert(ref_val::<V>(log, o, v) == writes[o]);
    } else {
        // Last transaction left `o` untouched: value and version are inherited.
        assert(state.object_values[o] == prefix_state.object_values[o]);
        assert(state.object_versions == advance_head(prefix_state.object_versions, writes.dom()));
        lemma_version_preserved_when_not_written(prefix_state.object_versions, writes.dom(), o);
        assert(state.get_version(o) == prefix_state.get_version(o));
        assert(prefix_state.object_values.contains_key(o));
        lemma_ref_val_matches_value_execution::<V>(prefix, o);
        assert(ref_val::<V>(log, o, v) == ref_val::<V>(prefix, o, v));
    }
}

/// `head_version` of an object not in the advanced write set is unchanged.
proof fn lemma_version_preserved_when_not_written(
    head: Map<ObjId, SeqNum>,
    writes: Set<ObjId>,
    o: ObjId,
)
    requires
        !writes.contains(o),
    ensures
        head_version(advance_head(head, writes), o) == head_version(head, o),
{
    let advanced = advance_head(head, writes);
    if head.contains_key(o) {
        assert(advanced.contains_key(o));
        assert(advanced[o] == head[o]);
    } else {
        assert(!advanced.contains_key(o));
    }
}

} // verus!
