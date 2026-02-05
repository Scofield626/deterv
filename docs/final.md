# Verified Deterministic Execution: A Walkthrough

**Abstract**\
This artifact presents a formally verified core for a deterministic execution engine. It proves final‑state equivalence between a concurrent scheduler and a fixed semantic log (intended order). The proof leverages capability‑based local reasoning, mechanized in Verus, to lift per‑object ordering invariants to global refinement.

## 1. Introduction

Deterministic execution is a cornerstone of modern replicated systems, ensuring that replicas diverge only when intended. While “determinism‑by‑construction” is a frequent claim, the gap between architectural intent and implementation reality remains a source of subtle bugs. This repository closes that gap by providing a mechanized proof of correctness for a core deterministic scheduler, the Versioned Dependency Controller (VDC).

We use a single notion of order: the **semantic log**, which is the external intended transaction order (e.g., consensus order). The proof shows that any concurrent execution that completes all tasks in this log yields the same final state as sequentially executing that log.

## 2. System Model

### 2.1 Sequential Reference Model (`sequential_model.rs`)

The ground truth for correctness is defined by `sequential_execution`. It models the system as:

- **State**: map of `ObjId -> SeqNum` (versions) and a set of executed `TaskId`s.
- **Transactions**: atomic units that read a set of object versions and write a new version to them.
- **Execution**: processing transactions one‑by‑one from a total order (the log).

This model captures the intended semantics: if transactions were run one at a time, what would the final state be?

### 2.2 Concurrent System (`task_ordering.rs`)

The concrete system executes tasks in parallel using the VDC. Each task follows:

1. Spawn (register with VDC)
1. Get dependencies (`get_prior_deps.rs`)
1. Await prior dependencies
1. Execute (abstracted away in the proof)
1. Complete & notify successors

`TaskState` captures lifecycle progress via `notify_states` and `task_predecessors`.

## 3. Verification Structure (Layered)

### Layer 0: Sequential Semantics

- `sequential_execution` defines the canonical semantics of a log.
- Used as the reference model for all refinement claims.

### Layer 1: Capability‑Based Local Ordering (`next_writer.rs`, `get_prior_deps.rs`)

- A task holds the capability for `(ObjId, SeqNum)` iff it is the unique task authorized to write that version.
- Capabilities are monotone and enforce per‑object ordering.
- This yields per‑object invariants: each object’s version increases in log order.

### Layer 2: Per‑Object → Global (Final State) (`lifting.rs`)

- `lemma_per_object_properties_lift_to_refinement` shows:
  If per‑object committed‑version properties hold for all objects, then the abstract concurrent state equals the sequential execution of the same log.
- When all tasks in the log have completed (`full_execution_complete`), the proof reduces to final‑state equivalence without requiring any completion order.

### Layer 3: Determinism Theorem (`lifting.rs`)

- `theorem_deterministic_execution` shows:
  If all tasks in the fixed semantic log have completed and per‑object properties hold, the final concurrent state equals `sequential_execution(log)`.

## 4. Minimal Necessary Lemma Sets

### 4.1 Final Determinism Against a Fixed Log

This is the smallest core needed to prove the final‑state equivalence `abstraction(dep_controller, task_state) == sequential_execution(log)` when all tasks in the log are complete.

**Needed definitions and lemmas:**

- `sequential_execution` and `ExecutionState` basics (`sequential_model.rs`).
- `abstraction` and `compute_committed_versions` (`refinement.rs`).
- `full_execution_complete` (`task_state.completed_tasks == log_task_ids(log)`).
- Per‑object property: `per_object_committed_version_matches` (`lifting.rs`).
- Per‑object to sequential version: `lemma_sequential_execution_get_version_last_writer` (`lifting.rs`).
- Well‑formedness for extensional equality:
  - `lemma_abstraction_well_formed_from_log` (`refinement.rs`)
  - `lemma_sequential_execution_well_formed` (`sequential_model.rs`).
- Extensional equality of execution states: `lemma_execution_state_ext_eq` (`sequential_model.rs`).

**Assumptions required (not derived):**

- `log_well_formed(log)`
- `map_matches_log_prefix(dep_controller.obj_task_map.contents, log, log.len())`
- `dep_controller.obj_task_map.contents.dom().finite()`
- `task_state.ordering_preserved()`
- `all_per_object_properties_hold(dep_controller, task_state, log)`

**Diagram: Final‑State Determinism Proof Flow (ASCII)**

```
Assumptions:
  log_well_formed
  map_matches_log_prefix
  ordering_preserved
  all_per_object_properties_hold
  full_execution_complete
        |
        v
per_object_committed_version_matches (for all objects)
        |
        v
lemma_sequential_execution_get_version_last_writer (per object)
        |
        v
abs_state.get_version(obj) == seq_state.get_version(obj) (for all objects)
        |
        +------------------------------+
        |                              |
        v                              v
lemma_abstraction_well_formed_from_log  lemma_sequential_execution_well_formed
        |                              |
        +--------------+---------------+
                       v
            lemma_execution_state_ext_eq
                       |
                       v
abstraction(dep_controller, task_state) == sequential_execution(log)
```

## 5. Implementation Details

- `concurrent_map.rs`: models the concurrent map as linearizable.
- Ghost code: extensive use of `spec` and `proof` functions to carry reasoning without runtime cost.
- The “next‑writer map” is a ghost mirror of the dependency map.

## 6. Discussion & Limitations

### 6.1 Artifacts vs. Necessary Code

- **DashMap vs. `concurrent_map.rs`**: verification assumes linearizability.
- **Abstracted execution logic**: only ordering is verified, not transaction internals.
- **Simplified types**: `ObjId` and `SeqNum` are abstract wrappers.

### 6.2 Scope of the Proof

- No nondeterminism (time/randomness).
- Write sets are fixed up‑front (no dynamic dependency discovery).
- Pessimistic concurrency only (no optimistic validate/abort).

## 7. Conclusion

This artifact demonstrates how to verify a deterministic scheduler without forcing tasks to complete in a fixed order. The proof is intentionally layered:

1. Local capability invariants
1. Per‑object correctness
1. Global final‑state refinement

This yields a strong determinism guarantee (final state equals sequential execution of the fixed log) while preserving real‑world concurrency freedom.
