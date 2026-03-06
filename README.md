# DeterV: Verified Deterministic Execution

Formal verification of deterministic concurrent execution using
[Verus](https://github.com/verus-lang/verus), paired with an executable
Tokio runtime that implements the verified protocol.

## Overview

DeterV proves that concurrent task execution produces the same result as
sequential execution, regardless of scheduling order. It combines:

1. **Machine-checked proofs** (Verus) — 35 verified lemmas covering the
   boundary contract, refinement, inductive generalization, and tokenized
   commit protocol.
1. **Executable runtime** (Tokio) — a `VersionedDependencyController` and
   `spawn_task` that implement the same await→execute→signal protocol as
   the ghost model, with documented structural correspondence.

The central result is the **determinism theorem**: any complete concurrent
execution that satisfies per-object version correctness produces the same
final state as the sequential reference model.

## Architecture

```
┌──────────────────────────────────────────────────────────────┐
│  Verified Ghost Model (Verus, machine-checked)              │
│                                                              │
│  framework/         Mechanism-agnostic core                  │
│    types.rs          ObjId, SeqNum, TaskId                   │
│    ghost_state.rs    DepState, Permit, resolved              │
│    boundary.rs       commit_effects + monotonicity lemmas    │
│    sequential_model  Transaction, sequential_execution       │
│    refinement.rs     Abstraction, determinism theorem,       │
│                      inductive N-task generalization          │
│                                                              │
│  sync/              Concrete ghost implementations           │
│    tracked/          Plain tracked ghost structs              │
│    tokenized/        CommitSM state machine + CommitProof    │
│    pessimistic/      Lifecycle, dep_controller, harnesses    │
├──────────────────────────────────────────────────────────────┤
│  Executable Runtime (Rust + Tokio, structurally verified)    │
│                                                              │
│  runtime/                                                    │
│    versioned_dependency_controller.rs   DashMap-based VDC    │
│    task.rs                              spawn_task protocol  │
│    correspondence.rs                    Formal correspondence│
│    types.rs                             Runtime ObjId/SeqNum │
└──────────────────────────────────────────────────────────────┘
```

## How Verification Works

The verification is structured in four layers, each building on the one below:

### Layer 1: Boundary Contract (machine-checked)

`commit_effects` is the single verified operation. It consumes a linear
`Permit` token and advances the ghost `DepState`:

```rust
pub proof fn commit_effects(tracked dep_state: &mut DepState, tracked permit: Permit)
    requires
        all_deps_resolved(*old(dep_state), permit),
        !old(dep_state).completed_tasks.contains(permit.task_id),
    ensures
        dep_state.head == advance_head(old(dep_state).head, permit.writes),
        dep_state.completed_tasks == old(dep_state).completed_tasks.insert(permit.task_id),
```

Both the ghost model and the sequential reference model use the same
`advance_head` function, making the abstraction a direct projection — no
simulation relation needed.

### Layer 2: Refinement Theorem (machine-checked)

The determinism theorem proves that ghost state equals sequential execution:

```rust
pub proof fn theorem_deterministic_execution(dep_state: DepState, log: Seq<Transaction>)
    requires
        log_well_formed(log),
        dep_state.completed_tasks == log_task_ids(log),
        forall|obj: ObjId| per_object_version_correct(dep_state, log, obj),
    ensures
        abstraction(dep_state) == sequential_execution(log),
```

The `per_object_version_correct` precondition is discharged by the inductive
N-task lemma (see below), so the theorem applies to arbitrary executions.

### Layer 3: Inductive Generalization (machine-checked)

Rather than proving correctness only for fixed-size harnesses (1–3 tasks),
`lemma_inductive_n_tasks` proves the property holds for arbitrary N.

The proof takes an *execution trace* — a `Seq<TraceEntry>` of
`(head, completed_tasks)` snapshots — as witness. The trace precondition
(`valid_execution_trace`) requires only *individual step* relationships:
each `trace[i+1].head == advance_head(trace[i].head, log[i].write_set)`.
The recursive proof (`lemma_trace_matches_prefix`) then builds up the
*cumulative* correspondence from base case to step N:

- **Base case** (n=0): empty trace entry matches `sequential_execution([])`.
- **Inductive step** (n-1 → n): both the trace and `sequential_step`
  apply `advance_head` with the same write set, so their per-object
  versions agree — the key insight that makes the proof go through.

This is non-circular: the precondition describes step-level relationships,
while the postcondition is the full-log correspondence. It genuinely
discharges the `per_object_version_correct` precondition of
`theorem_deterministic_execution`.

### Layer 4: Runtime Correspondence (structural)

The Tokio runtime cannot be directly verified by Verus (it uses async,
`DashMap`, `Arc<Notify>`), but it follows the same protocol:

| Runtime step | Ghost step |
|-----------------------------------|-----------------------------------|
| `get_prior_dependency_and_update` | `register_task` (produces Permit) |
| `prior_notify.notified().await` | `await_deps_proof` |
| `body().await` | business logic (orthogonal) |
| `notify.notify_one()` | `notify_successors` |

Commit-before-signal ordering is structurally guaranteed: the task body
completes before `notify_one()` runs because they are sequential statements
in the same `async` block. In the ghost model, this is enforced by
`CommitProof` linearity. See `runtime/correspondence.rs` for the full
mapping.

**Task-ID uniqueness** is enforced at two levels:

- `VersionedDependencyController::next_task_id()` returns monotonically
  increasing IDs, guaranteeing uniqueness for callers that use it.
- In debug builds, `get_prior_dependency_and_update` panics on duplicate
  task IDs, catching violations of the ghost model's
  `!completed_tasks.contains(task_id)` precondition early.

### Tokenized Path

The tokenized implementation (`sync/tokenized/`) provides a second
verified commit path using Verus's `tokenized_state_machine` macro.
`TokenizedCommitCtx::commit_and_prove` wraps the tokenized transition and
returns a `CommitProof`, matching the pessimistic protocol's API and
enabling the same commit-before-signal enforcement.

## Files

### Framework (`framework/`)

| File | Description |
|------|-------------|
| `types.rs` | `ObjId`, `SeqNum`, `TaskId`, `INITIAL_VERSION` |
| `ghost_state.rs` | `DepState`, `Permit`, `resolved`, `all_deps_resolved` |
| `boundary.rs` | `commit_effects` contract + monotonicity + inductive chain lemma |
| `sequential_model.rs` | `Transaction`, `ExecutionState`, `sequential_execution` |
| `refinement.rs` | Abstraction, lifting, determinism theorem, inductive N-task lemma |

### Concrete Implementations (`sync/`)

| Directory | Description |
|-----------|-------------|
| `sync/tracked/` | Plain `tracked` ghost struct implementation |
| `sync/tokenized/` | `CommitSM` tokenized state machine + `commit_and_prove` |
| `sync/pessimistic/` | Permit construction, lifecycle, dep_controller, runtime adapters, harness |

### Runtime (`runtime/`)

| File | Description |
|------|-------------|
| `versioned_dependency_controller.rs` | DashMap-based dependency tracking |
| `task.rs` | `spawn_task` with ghost correspondence annotations |
| `correspondence.rs` | Formal runtime↔ghost correspondence documentation |
| `types.rs` | Runtime `ObjId`, `SeqNum`, `TaskID` |

## Trust Boundary

| Verified (machine-checked, 36 lemmas) | Trusted |
|----------------------------------------|---------|
| `commit_effects` pre/post | `register_task` (models DashMap registration) |
| `commit_and_prove` (both paths) | `await_deps_proof` (models async await) |
| `advance_head`, `head_version` | `register_task` (models DashMap mutation) |
| Monotonicity lemmas | `init_controller` (models initial state) |
| Inductive chain + N-task lemma | Runtime↔ghost correspondence (structural) |
| Lifting lemma | `remove_dependency` safety (documented) |
| Determinism theorem | Task-ID uniqueness (allocator + debug assert) |
| Controller invariant preservation | |
| Sequential model properties | |

## Running Verification

### Prerequisites

Install Verus from [releases](https://github.com/verus-lang/verus/releases):

```bash
wget https://github.com/verus-lang/verus/releases/latest/download/verus-x86_64-linux.zip
unzip verus-x86_64-linux.zip
```

### Verify (Verus)

```bash
verus --crate-type lib mod.rs
```

Expected output:

```text
verification results:: 35 verified, 0 errors
```

### Test (Runtime)

```bash
cargo test
```

Expected output: 12 tests passing (9 unit + 3 integration).
