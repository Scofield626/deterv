// Copyright (c) Mysten Labs, Inc.
// SPDX-License-Identifier: Apache-2.0
//! Refinement: direct projection from ghost state to sequential model.
//!
//! The abstraction function is a trivial projection — `DepState.head` *is*
//! the sequential model's `object_versions`, and `completed_tasks` maps
//! directly.  The lifting lemma and determinism theorem compose per-object
//! properties into the global result.
use super::boundary::{advance_head, head_version};
use super::concurrent_ghost::WritePermit;
use super::sequential_model::*;
use super::types::*;
use vstd::map::Map;
use vstd::prelude::*;
use vstd::seq::Seq;
use vstd::set::Set;

verus! {

// =============================================================================
// ABSTRACTION FUNCTION
// =============================================================================
/// Direct projection: DepState → ExecutionState.
///
/// No extra computation needed — head *is* object_versions.
pub open spec fn abstraction(dep_state: DepState) -> ExecutionState {
    ExecutionState { object_versions: dep_state.head, executed_tasks: dep_state.completed_tasks }
}

// =============================================================================
// PER-OBJECT PROPERTIES
// =============================================================================
/// Per-object property: the committed version for `obj` in the ghost state
/// matches the version produced by sequential execution of the log.
pub open spec fn per_object_version_correct(
    dep_state: DepState,
    log: Seq<Transaction>,
    obj: ObjId,
) -> bool {
    abstraction(dep_state).get_version(obj) == sequential_execution(log).get_version(obj)
}

// =============================================================================
// HELPER: last_writer_in_prefix
// =============================================================================
/// Index of the last transaction writing to `obj` in `log[0..prefix_len]`.
/// Returns `None` if no such transaction exists.
pub open spec fn last_writer_in_prefix(
    obj: ObjId,
    log: Seq<Transaction>,
    prefix_len: int,
) -> Option<int> {
    if exists|i: int|
        0 <= i < prefix_len && #[trigger] log[i].write_set.contains(obj) && forall|j: int|
            #![auto]
            (i < j < prefix_len) ==> !log[j].write_set.contains(obj) {
        Some(
            choose|i: int|
                0 <= i < prefix_len && #[trigger] log[i].write_set.contains(obj) && forall|j: int|
                    #![auto]
                    (i < j < prefix_len) ==> !log[j].write_set.contains(obj),
        )
    } else {
        None
    }
}

/// Step lemma for last_writer_in_prefix.
pub proof fn lemma_last_writer_in_prefix_step(obj: ObjId, log: Seq<Transaction>, prefix_len: int)
    requires
        0 < prefix_len <= log.len(),
    ensures
        if log[prefix_len - 1].write_set.contains(obj) {
            last_writer_in_prefix(obj, log, prefix_len) == Some(prefix_len - 1)
        } else {
            last_writer_in_prefix(obj, log, prefix_len) == last_writer_in_prefix(
                obj,
                log,
                prefix_len - 1,
            )
        },
{
}

/// Sequential execution's get_version: written objects get next_spec, others unchanged.
///
/// This is a step-level property, not inductive over the full log.
/// The full log correspondence is established via per_object_version_correct
/// which is an assumption of the determinism theorem.
// =============================================================================
// LIFTING LEMMA
// =============================================================================
/// Per-object lifting: if every object's version matches, the whole state matches.
pub proof fn lemma_per_object_lifting(dep_state: DepState, log: Seq<Transaction>)
    requires
        log_well_formed(log),
        dep_state.completed_tasks == log_task_ids(log),
        abstraction(dep_state).well_formed(),
        sequential_execution(log).well_formed(),
        forall|obj: ObjId| per_object_version_correct(dep_state, log, obj),
    ensures
        abstraction(dep_state) == sequential_execution(log),
{
    let abs_state = abstraction(dep_state);
    let seq_state = sequential_execution(log);

    lemma_sequential_execution_executed_tasks(log);

    assert(abs_state.executed_tasks == seq_state.executed_tasks) by {
        assert(abs_state.executed_tasks == dep_state.completed_tasks);
        assert(dep_state.completed_tasks == log_task_ids(log));
        assert(seq_state.executed_tasks == log_task_ids(log));
    }

    assert forall|obj: ObjId| abs_state.get_version(obj) == seq_state.get_version(obj) by {
        assert(per_object_version_correct(dep_state, log, obj));
    }

    lemma_execution_state_ext_eq(abs_state, seq_state);
}

// =============================================================================
// DETERMINISM THEOREM
// =============================================================================
/// Main theorem: if per-object versions are correct and completed tasks match
/// the log, then the ghost state refines to sequential execution.
pub proof fn theorem_deterministic_execution(dep_state: DepState, log: Seq<Transaction>)
    requires
        log_well_formed(log),
        dep_state.completed_tasks == log_task_ids(log),
        abstraction(dep_state).well_formed(),
        sequential_execution(log).well_formed(),
        forall|obj: ObjId| per_object_version_correct(dep_state, log, obj),
    ensures
        abstraction(dep_state) == sequential_execution(log),
{
    lemma_per_object_lifting(dep_state, log);
}

// =============================================================================
// INDUCTIVE PROOF OVER N TASKS
// =============================================================================
/// An execution trace entry: a snapshot of (head, completed_tasks) at one
/// point in the execution.  Using a plain `struct` (not `tracked`) so
/// `Seq<TraceEntry>` is a pure spec-level sequence.
pub struct TraceEntry {
    pub head: Map<ObjId, SeqNum>,
    pub completed_tasks: Set<TaskId>,
}

/// A valid execution trace for `log`:
///   - `trace.len() == log.len() + 1`
///   - `trace[0]` is the initial state (empty head, empty completed_tasks)
///   - Each step `i` applies `advance_head` with `log[i].write_set`
///     and inserts `log[i].task_id` into completed_tasks
///
/// This captures what `commit_effects` does at each step, without
/// assuming the cumulative correspondence that we want to prove.
pub open spec fn valid_execution_trace(trace: Seq<TraceEntry>, log: Seq<Transaction>) -> bool {
    &&& trace.len() == log.len() + 1
    &&& trace[0].head == Map::<ObjId, SeqNum>::empty()
    &&& trace[0].completed_tasks == Set::<TaskId>::empty()
    &&& forall|i: int|
        0 <= i < log.len() ==> #[trigger] trace[i + 1].head == advance_head(
            trace[i].head,
            log[i].write_set,
        ) && trace[i + 1].completed_tasks == trace[i].completed_tasks.insert(log[i].task_id)
}

/// MAX_VERSION guard at every step: existing written objects have head < MAX_VERSION.
pub open spec fn trace_no_overflow(trace: Seq<TraceEntry>, log: Seq<Transaction>) -> bool {
    forall|i: int, obj: ObjId|
        0 <= i < log.len() && log[i].write_set.contains(obj)
            && #[trigger] trace[i].head.contains_key(obj) ==> trace[i].head[obj].can_advance()
}

/// Helper: lift a `TraceEntry` to a `DepState` for use with abstraction/specs.
pub open spec fn trace_to_dep_state(entry: TraceEntry) -> DepState {
    DepState { head: entry.head, completed_tasks: entry.completed_tasks }
}

proof fn lemma_advance_head_matches_sequential_step(
    old_head: Map<ObjId, SeqNum>,
    old_seq: ExecutionState,
    txn: Transaction,
    obj: ObjId,
)
    requires
        head_version(old_head, obj) == old_seq.get_version(obj),
    ensures
        head_version(advance_head(old_head, txn.write_set), obj) == sequential_step(
            old_seq,
            txn,
        ).get_version(obj),
{
    let new_head = advance_head(old_head, txn.write_set);
    lemma_sequential_step_get_version(old_seq, txn, obj);

    if txn.write_set.contains(obj) {
        assert(new_head.contains_key(obj));
        assert(new_head[obj] == head_version(old_head, obj).next_spec());
        assert(head_version(new_head, obj) == new_head[obj]);
        assert(sequential_step(old_seq, txn).get_version(obj) == old_seq.get_version(
            obj,
        ).next_spec());
    } else if old_head.contains_key(obj) {
        assert(new_head.contains_key(obj));
        assert(new_head[obj] == old_head[obj]);
        assert(head_version(new_head, obj) == new_head[obj]);
        assert(head_version(old_head, obj) == old_head[obj]);
        assert(sequential_step(old_seq, txn).get_version(obj) == old_seq.get_version(obj));
    } else {
        assert(!new_head.contains_key(obj));
        assert(head_version(new_head, obj).value == INITIAL_VERSION);
        assert(head_version(old_head, obj).value == INITIAL_VERSION);
        assert(sequential_step(old_seq, txn).get_version(obj) == old_seq.get_version(obj));
    }
}

proof fn lemma_log_task_ids_push(log: Seq<Transaction>, txn: Transaction)
    ensures
        log_task_ids(log.push(txn)) =~= log_task_ids(log).insert(txn.task_id),
{
    let pushed = log.push(txn);
    assert forall|tid: TaskId| log_task_ids(pushed).contains(tid) implies log_task_ids(
        log,
    ).contains(tid) || tid == txn.task_id by {
        let i = choose|i: int| 0 <= i < pushed.len() && #[trigger] pushed[i].task_id == tid;
        if i < log.len() {
            assert(pushed[i] == log[i]);
        } else {
            assert(i == log.len());
            assert(pushed[i] == txn);
        }
    }
    assert forall|tid: TaskId|
        log_task_ids(log).contains(tid) || tid == txn.task_id implies log_task_ids(pushed).contains(
        tid,
    ) by {
        if log_task_ids(log).contains(tid) {
            let i = choose|i: int| 0 <= i < log.len() && #[trigger] log[i].task_id == tid;
            assert(0 <= i < pushed.len());
            assert(pushed[i] == log[i]);
        } else {
            assert(tid == txn.task_id);
            assert(0 <= pushed.len() - 1 < pushed.len());
            assert(pushed[pushed.len() - 1] == txn);
        }
    }
}

proof fn lemma_log_task_ids_take_step(log: Seq<Transaction>, n: int)
    requires
        0 < n <= log.len(),
    ensures
        log_task_ids(log.take(n)) =~= log_task_ids(log.take(n - 1)).insert(log[n - 1].task_id),
{
    let prefix = log.take(n - 1);
    let last = log[n - 1];
    let curr = log.take(n);

    assert(curr =~= prefix.push(last)) by {
        assert forall|i: int| #![auto] 0 <= i < curr.len() implies curr[i] == prefix.push(
            last,
        )[i] by {
            if i < n - 1 {
                assert(curr[i] == log[i]);
                assert(prefix[i] == log[i]);
            } else {
                assert(i == n - 1);
                assert(curr[i] == log[n - 1]);
            }
        }
    }
    lemma_log_task_ids_push(prefix, last);
    assert(log_task_ids(curr) =~= log_task_ids(prefix.push(last))) by {
        assert forall|tid: TaskId|
            #![auto]
            log_task_ids(curr).contains(tid) == log_task_ids(prefix.push(last)).contains(tid) by {
            if log_task_ids(curr).contains(tid) {
                let i = choose|i: int| 0 <= i < curr.len() && #[trigger] curr[i].task_id == tid;
                assert(prefix.push(last)[i] == curr[i]);
            } else if log_task_ids(prefix.push(last)).contains(tid) {
                let i = choose|i: int|
                    0 <= i < prefix.push(last).len() && #[trigger] prefix.push(last)[i].task_id
                        == tid;
                assert(curr[i] == prefix.push(last)[i]);
            }
        }
    }
}

/// Core inductive lemma: for a valid execution trace, `trace[n]` matches
/// `sequential_execution(log.take(n))` at every prefix position.
///
/// This is genuinely inductive — the precondition describes *individual step*
/// relationships (each `trace[i+1]` is `advance_head` of `trace[i]`), and
/// the postcondition is the *cumulative* correspondence at position `n`.
/// The recursion builds up from the base case (n=0) through each step.
pub proof fn lemma_trace_matches_prefix(trace: Seq<TraceEntry>, log: Seq<Transaction>, n: int)
    requires
        0 <= n <= log.len(),
        log_well_formed(log),
        valid_execution_trace(trace, log),
        trace_no_overflow(trace, log),
    ensures
        forall|obj: ObjId|
            abstraction(trace_to_dep_state(trace[n])).get_version(obj) == sequential_execution(
                log.take(n),
            ).get_version(obj),
        trace[n].completed_tasks == log_task_ids(log.take(n)),
    decreases n,
{
    if n == 0 {
        // Base case: empty state matches empty log prefix
        assert(log.take(0) =~= Seq::<Transaction>::empty());
        assert(sequential_execution(log.take(0)) == ExecutionState::init());
        assert(log_task_ids(log.take(0)) =~= Set::<TaskId>::empty());
    } else {
        // Inductive hypothesis: trace[n-1] matches log.take(n-1)
        lemma_trace_matches_prefix(trace, log, n - 1);

        let old_entry = trace[n - 1];
        let new_entry = trace[n];
        let txn = log[n - 1];

        // Trigger the valid_execution_trace step for index n-1
        assert(0 <= n - 1 < log.len());

        let old_dep = trace_to_dep_state(old_entry);
        let new_dep = trace_to_dep_state(new_entry);

        // Sequential model step
        lemma_sequential_execution_take_step(log, n - 1);
        let old_seq = sequential_execution(log.take(n - 1));
        let new_seq = sequential_execution(log.take(n));
        assert(new_seq == sequential_step(old_seq, txn));

        assert(new_entry.head == advance_head(old_entry.head, txn.write_set));
        assert(new_entry.completed_tasks == old_entry.completed_tasks.insert(txn.task_id));

        // Per-object: both sides apply the same single-step version update.
        assert forall|obj: ObjId|
            #![auto]
            abstraction(new_dep).get_version(obj) == new_seq.get_version(obj) by {
            assert(head_version(old_entry.head, obj) == abstraction(old_dep).get_version(obj));
            assert(abstraction(old_dep).get_version(obj) == old_seq.get_version(obj));
            lemma_advance_head_matches_sequential_step(old_entry.head, old_seq, txn, obj);
            assert(head_version(new_entry.head, obj) == new_seq.get_version(obj));
            assert(abstraction(new_dep).get_version(obj) == head_version(new_entry.head, obj));
        }

        // completed_tasks correspondence
        lemma_log_task_ids_take_step(log, n);
        assert(new_entry.completed_tasks == log_task_ids(log.take(n)));
    }
}

/// General inductive theorem: for any valid execution trace of a well-formed
/// log, `per_object_version_correct` holds for the final state.
///
/// This genuinely discharges the `per_object_version_correct` precondition
/// of `theorem_deterministic_execution` for arbitrary N-task executions.
/// The proof is non-circular: the precondition describes *individual step*
/// relationships (each `trace[i+1]` is `advance_head` of `trace[i]`),
/// while the postcondition is the *cumulative* property that the final
/// state matches `sequential_execution(log)`.
pub proof fn lemma_inductive_n_tasks(trace: Seq<TraceEntry>, log: Seq<Transaction>)
    requires
        log_well_formed(log),
        valid_execution_trace(trace, log),
        trace_no_overflow(trace, log),
    ensures
        forall|obj: ObjId|
            per_object_version_correct(trace_to_dep_state(trace[log.len() as int]), log, obj),
{
    lemma_trace_matches_prefix(trace, log, log.len() as int);
    let final_dep = trace_to_dep_state(trace[log.len() as int]);
    assert(log.take(log.len() as int) =~= log);
    assert forall|obj: ObjId| per_object_version_correct(final_dep, log, obj) by {
        assert(abstraction(final_dep).get_version(obj) == sequential_execution(
            log.take(log.len() as int),
        ).get_version(obj));
    }
}

// =============================================================================
// RUNTIME ↔ LOG BRIDGE (Deliverable 1)
// =============================================================================
/// The runtime↔log correspondence premise, stated per object.
///
/// For every object whose log write count keeps it below `MAX_VERSION`, the
/// harvested committed version in `final_dep` equals
/// `INITIAL_VERSION + write_count(log, obj)`.
///
/// IMPORTANT (honesty): the concurrent runtime materializes **no**
/// `Seq<Transaction>` log — `log` is a pure spec artifact (see `NOTES.md`), so
/// this equality has no carrier in `verified_rt/`. It is therefore stated as an
/// explicit *premise* of the bridging lemmas below, **not** baked in via a new
/// `assume`/`external_body`/`assume_specification`. As a premise it adds zero
/// trust; it makes the single open dependency (the runtime's per-object commit
/// count equals the abstract log's per-object write count) visible at the type
/// level. The verified harvest of correction A would discharge the
/// `head == INITIAL + commit_count` half of this; the remaining
/// `commit_count == write_count` half is the residual sequential VDC fact that
/// the current runtime cannot express without emitting a log.
pub open spec fn head_matches_write_counts(final_dep: DepState, log: Seq<Transaction>) -> bool {
    forall|obj: ObjId|
        #![auto]
        INITIAL_VERSION + write_count(log, obj) <= MAX_VERSION ==> head_version(
            final_dep.head,
            obj,
        ).value == INITIAL_VERSION + write_count(log, obj)
}

/// BRIDGING LEMMA — version determinism (explicit premise, NO new trust).
///
/// Given the runtime↔log correspondence (`head_matches_write_counts`) and a
/// per-object no-overflow bound, the concurrent runtime's per-object committed
/// versions equal the sequential model's.
///
/// This is the **version-only** conclusion (correction B): `store.apply` is
/// `external_body`, so object *values* are out of scope; this lemma speaks only
/// about per-object VERSIONS. It needs only the writer-side version premise —
/// **not** `completed_tasks` — so it is independent of reader-task completion
/// (correction C): version determinism does not depend on which read-only tasks
/// ran.
pub proof fn lemma_runtime_version_refines_sequential(final_dep: DepState, log: Seq<Transaction>)
    requires
        forall|obj: ObjId| #![auto] INITIAL_VERSION + write_count(log, obj) <= MAX_VERSION,
        head_matches_write_counts(final_dep, log),
    ensures
        forall|obj: ObjId|
            abstraction(final_dep).get_version(obj) == sequential_execution(log).get_version(obj),
{
    assert forall|obj: ObjId|
        abstraction(final_dep).get_version(obj) == sequential_execution(log).get_version(obj) by {
        lemma_seq_exec_version_is_write_count(log, obj);
        // premise: head_version(final_dep.head, obj).value == INITIAL + write_count(log, obj)
        // lemma:   sequential_execution(log).get_version(obj).value == INITIAL + write_count(log, obj)
        // abstraction(final_dep).get_version(obj) == head_version(final_dep.head, obj)
        assert(abstraction(final_dep).get_version(obj) == head_version(final_dep.head, obj));
        assert(abstraction(final_dep).get_version(obj).value == sequential_execution(
            log,
        ).get_version(obj).value);
    }
}

/// BRIDGING LEMMA — full `ExecutionState` (explicit premises, NO new trust).
///
/// Adds the reader-inclusive completion premise
/// (`completed_tasks == log_task_ids(log)`) and well-formedness, then chains
/// through `theorem_deterministic_execution` to conclude the full abstraction
/// equality. The completion premise is the honest carrier for reader tasks that
/// have no write slot / no terminal-permit witness (correction C): it is a
/// stated hypothesis, not an asserted fact. The version side is discharged by
/// `lemma_runtime_version_refines_sequential` from the runtime↔log premise.
pub proof fn lemma_runtime_refines_sequential(final_dep: DepState, log: Seq<Transaction>)
    requires
        log_well_formed(log),
        final_dep.completed_tasks == log_task_ids(log),
        abstraction(final_dep).well_formed(),
        sequential_execution(log).well_formed(),
        forall|obj: ObjId| #![auto] INITIAL_VERSION + write_count(log, obj) <= MAX_VERSION,
        head_matches_write_counts(final_dep, log),
    ensures
        abstraction(final_dep) == sequential_execution(log),
{
    lemma_runtime_version_refines_sequential(final_dep, log);
    assert forall|obj: ObjId| per_object_version_correct(final_dep, log, obj) by {
        assert(abstraction(final_dep).get_version(obj) == sequential_execution(log).get_version(
            obj,
        ));
    }
    theorem_deterministic_execution(final_dep, log);
}

// =============================================================================
// TOP THEOREM — harvest terminal permits, then bridge (Phase 3; A/B/C)
// =============================================================================
/// The harvested per-object head: each object's committed version is read from
/// the terminal `WritePermit` the dispatcher holds for it.
///
/// Correctness of this read as *the* authoritative committed version is the
/// verified harvest kernel `lemma_permits_agree_on_authority`
/// (`concurrent_boundary.rs`): any witness of that object's authority reports the
/// same version, so the terminal permit's version is well-defined and
/// authoritative — established by a single `agree`, no new trust.
pub open spec fn harvested_head(terminal_permits: Map<ObjId, WritePermit>) -> Map<ObjId, SeqNum> {
    Map::new(
        |obj: ObjId| terminal_permits.contains_key(obj),
        |obj: ObjId| terminal_permits[obj].version(),
    )
}

/// The harvested `DepState`: harvested head plus the completed-tasks set.
pub open spec fn harvested_dep_state(
    terminal_permits: Map<ObjId, WritePermit>,
    completed_tasks: Set<TaskId>,
) -> DepState {
    DepState { head: harvested_head(terminal_permits), completed_tasks }
}

/// TOP THEOREM: the concurrent runtime's harvested state refines
/// `sequential_execution(log)` over per-object VERSIONS.
///
/// This is the analogue of NR's composed theorem, assembled from:
///   - the **verified harvest** (`lemma_permits_agree_on_authority`): the terminal
///     `WritePermit` the dispatcher holds for `obj` is `obj`'s authoritative
///     committed version (correction A — single `agree`, no `external_body`
///     drain, no new trust);
///   - **L1∘L2** via `lemma_runtime_refines_sequential` /
///     `theorem_deterministic_execution`.
///
/// Corrections applied:
///   - **B (versions only):** the conclusion is the full `ExecutionState`
///     equality, but its content is per-object VERSIONS + the executed-task set;
///     object *values* are out of scope (`store.apply` is `external_body`).
///   - **C (reader completion):** `completed_tasks == log_task_ids(log)` is an
///     explicit premise — the honest carrier for read-only tasks with no write
///     slot. The pure version-determinism fact
///     (`lemma_runtime_version_refines_sequential`) does not need it.
///
/// Remaining premises (all explicit; none added to the TCB):
///   - `version_is_write_count`: each held terminal permit's version equals
///     `INITIAL + write_count(log, obj)`. **This is the single residual sequential
///     fact** — the runtime↔log correspondence. The runtime materializes no
///     `Seq<Transaction>` log (see `NOTES.md`), so it has no carrier and is stated
///     as a premise, NOT an assume/external_body. The harvest discharges the
///     `head == permit.version()` half; this premise is the
///     `permit.version() == INITIAL + write_count` half.
///   - `coverage`: every written object has a terminal permit (dispatcher
///     retained one terminal slot per written object — sequential bookkeeping).
pub proof fn theorem_runtime_refines_sequential(
    terminal_permits: Map<ObjId, WritePermit>,
    completed_tasks: Set<TaskId>,
    log: Seq<Transaction>,
)
    requires
        log_well_formed(log),
        completed_tasks == log_task_ids(log),
        sequential_execution(log).well_formed(),
        abstraction(harvested_dep_state(terminal_permits, completed_tasks)).well_formed(),
        forall|obj: ObjId| #![auto] INITIAL_VERSION + write_count(log, obj) <= MAX_VERSION,
        // residual runtime↔log premise (no carrier in runtime; NOT an assume):
        forall|obj: ObjId|
            #![auto]
            terminal_permits.contains_key(obj) ==> terminal_permits[obj].version().value
                == INITIAL_VERSION + write_count(log, obj),
        // coverage: every written object has a terminal permit:
        forall|obj: ObjId|
            #![auto]
            write_count(log, obj) > 0 ==> terminal_permits.contains_key(obj),
    ensures
        abstraction(harvested_dep_state(terminal_permits, completed_tasks)) == sequential_execution(
            log,
        ),
{
    let dep = harvested_dep_state(terminal_permits, completed_tasks);
    assert(head_matches_write_counts(dep, log)) by {
        assert forall|obj: ObjId|
            #![auto]
            INITIAL_VERSION + write_count(log, obj) <= MAX_VERSION implies head_version(
            dep.head,
            obj,
        ).value == INITIAL_VERSION + write_count(log, obj) by {
            if terminal_permits.contains_key(obj) {
                assert(dep.head.contains_key(obj));
                assert(dep.head[obj] == terminal_permits[obj].version());
            } else {
                // coverage contrapositive: no permit ==> write_count == 0
                assert(write_count(log, obj) == 0);
                assert(!dep.head.contains_key(obj));
            }
        }
    }
    lemma_runtime_refines_sequential(dep, log);
}

// =============================================================================
// COROLLARIES
// =============================================================================
/// Any two complete executions of the same log produce the same state.
pub proof fn corollary_execution_determinism(
    dep_state1: DepState,
    dep_state2: DepState,
    log: Seq<Transaction>,
)
    requires
        log_well_formed(log),
        dep_state1.completed_tasks == log_task_ids(log),
        dep_state2.completed_tasks == log_task_ids(log),
        abstraction(dep_state1).well_formed(),
        abstraction(dep_state2).well_formed(),
        sequential_execution(log).well_formed(),
        forall|obj: ObjId| per_object_version_correct(dep_state1, log, obj),
        forall|obj: ObjId| per_object_version_correct(dep_state2, log, obj),
    ensures
        abstraction(dep_state1) == abstraction(dep_state2),
{
    theorem_deterministic_execution(dep_state1, log);
    theorem_deterministic_execution(dep_state2, log);
}

} // verus!
