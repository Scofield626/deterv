// Copyright (c) Mysten Labs, Inc.
// SPDX-License-Identifier: Apache-2.0
//! Composition of the version refinement with the value refinement.
//!
//! `refinement.rs` proves the per-object *versions* of a valid execution trace
//! match `sequential_execution(log)`. This module is the value-side analogue:
//! a valid *value* trace's per-object *values* match `value_execution(log)` and
//! hence `ref_val`. The top-level theorem composes the two — version says
//! *when*, value says *what* — into full store determinism: every object holds
//! the reference value at the version the sequential model assigns it.
//!
//! Like `refinement.rs`, the proof is log-free at runtime: traces capture only
//! individual `value_step` relationships; the cumulative correspondence is
//! reconstructed here at the spec level and never executed.
use super::sequential_model::*;
use super::types::*;
use super::value_model::*;
use vstd::prelude::*;
use vstd::seq::Seq;

verus! {

// ===========================================================================
// VALUE TRACE (parallel to valid_execution_trace / lemma_inductive_n_tasks)
// ===========================================================================
/// A valid value-execution trace for `log`: starts at the initial state and
/// each step applies `value_step` with the corresponding transaction. This is
/// what the runtime does at each commit, without assuming the cumulative
/// correspondence we want to prove.
pub open spec fn valid_value_trace<V>(trace: Seq<ValueState<V>>, log: Seq<ValueTxn>) -> bool {
    &&& trace.len() == log.len() + 1
    &&& trace[0] == ValueState::<V>::init()
    &&& forall|i: int|
        0 <= i < log.len() ==> #[trigger] trace[i + 1] == value_step(trace[i], log[i])
}

/// Core inductive lemma: a valid value trace matches `value_execution` at every
/// prefix. Genuinely inductive — the hypothesis is per-step, the conclusion is
/// the cumulative state at `n`.
pub proof fn lemma_value_trace_matches_prefix<V>(
    trace: Seq<ValueState<V>>,
    log: Seq<ValueTxn>,
    n: int,
)
    requires
        0 <= n <= log.len(),
        valid_value_trace(trace, log),
    ensures
        trace[n] == value_execution::<V>(log.take(n)),
    decreases n,
{
    if n == 0 {
        assert(log.take(0) =~= Seq::<ValueTxn>::empty());
    } else {
        lemma_value_trace_matches_prefix(trace, log, n - 1);
        lemma_value_execution_take_step::<V>(log, n - 1);
        assert(trace[n] == value_step(trace[n - 1], log[n - 1]));
    }
}

/// The final entry of a valid value trace is the full value execution.
pub proof fn lemma_value_trace_final<V>(trace: Seq<ValueState<V>>, log: Seq<ValueTxn>)
    requires
        valid_value_trace(trace, log),
    ensures
        trace[log.len() as int] == value_execution::<V>(log),
{
    lemma_value_trace_matches_prefix(trace, log, log.len() as int);
    assert(log.take(log.len() as int) =~= log);
}

// ===========================================================================
// VERSION CORRESPONDENCE: value_execution versions == sequential versions
// ===========================================================================
/// A value log and a version log describe the same schedule: at each step the
/// value transaction writes exactly the objects the version transaction
/// advances. This is the shared task behavior — `write_set == task_fn(..).dom()`
/// evaluated against the running value state.
pub open spec fn logs_correspond<V>(vlog: Seq<ValueTxn>, tlog: Seq<Transaction>) -> bool {
    &&& vlog.len() == tlog.len()
    &&& forall|i: int|
        0 <= i < vlog.len() ==> #[trigger] value_txn_matches_write_set(
            value_execution::<V>(vlog.take(i)),
            vlog[i],
            tlog[i].access_set,
        )
}

/// Under correspondence, the value execution's versions match the version
/// model's `sequential_execution` at every prefix.
pub proof fn lemma_value_versions_refine_sequential<V>(
    vlog: Seq<ValueTxn>,
    tlog: Seq<Transaction>,
    n: int,
)
    requires
        logs_correspond::<V>(vlog, tlog),
        0 <= n <= vlog.len(),
    ensures
        value_execution::<V>(vlog.take(n)).object_versions == sequential_execution(
            tlog.take(n),
        ).object_versions,
    decreases n,
{
    if n == 0 {
        assert(vlog.take(0) =~= Seq::<ValueTxn>::empty());
        assert(tlog.take(0) =~= Seq::<Transaction>::empty());
        assert(value_execution::<V>(vlog.take(0)).object_versions =~= sequential_execution(
            tlog.take(0),
        ).object_versions);
    } else {
        lemma_value_versions_refine_sequential::<V>(vlog, tlog, n - 1);
        lemma_value_execution_take_step::<V>(vlog, n - 1);
        lemma_sequential_execution_take_step(tlog, n - 1);

        let vstate = value_execution::<V>(vlog.take(n - 1));
        // Correspondence at index n-1 gives the write-set match.
        assert(value_txn_matches_write_set(vstate, vlog[n - 1], tlog[n - 1].access_set));
        lemma_value_step_versions_match_write_set::<V>(vstate, vlog[n - 1], tlog[n - 1].access_set);
    }
}

// ===========================================================================
// TOP-LEVEL: STORE DETERMINISM = VERSION REFINEMENT ∘ VALUE REFINEMENT
// ===========================================================================
/// Full store determinism. For a valid value trace of a corresponding
/// (value, version) log pair:
///   - **version** — the store's per-object versions match `sequential_execution`;
///   - **value**   — every object holds the reference value `ref_val` at the
///     version it has reached.
///
/// Together these pin the entire store state: the schedule-independent version
/// sequence (`refinement.rs`) and the deterministic value at each version.
pub proof fn theorem_store_determinism<V>(
    trace: Seq<ValueState<V>>,
    vlog: Seq<ValueTxn>,
    tlog: Seq<Transaction>,
    o: ObjId,
)
    requires
        valid_value_trace::<V>(trace, vlog),
        logs_correspond::<V>(vlog, tlog),
        value_execution::<V>(vlog).object_values.contains_key(o),
    ensures
// Version refinement: store versions == sequential model versions.

        trace[vlog.len() as int].object_versions == sequential_execution(tlog).object_versions,
        // Value refinement: o holds its reference value at the reached version.
        trace[vlog.len() as int].object_values[o] == ref_val::<V>(
            vlog,
            o,
            trace[vlog.len() as int].get_version(o),
        ),
{
    lemma_value_trace_final::<V>(trace, vlog);
    lemma_value_versions_refine_sequential::<V>(vlog, tlog, vlog.len() as int);
    assert(vlog.take(vlog.len() as int) =~= vlog);
    assert(tlog.take(tlog.len() as int) =~= tlog);
    lemma_ref_val_matches_value_execution::<V>(vlog, o);
}

} // verus!
