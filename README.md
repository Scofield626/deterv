# DeterV: Verified Deterministic Execution

Formal verification of deterministic concurrent execution using
[Verus](https://github.com/verus-lang/verus), paired with:

- a verified implementation in `verified_rt/`
- an unverified Tokio implementation in `unverified_rt/`

## Overview

DeterV proves that concurrent task execution produces the same result as
sequential execution, regardless of scheduling order. It combines:

1. **Machine-checked proofs** (Verus) — the determinism framework, protocol,
   and `verified_rt/` runtime refinement are mechanically checked.
1. **Verified implementation** (`verified_rt/`) — a synchronous thread-pool
   runtime whose register→wait→commit→signal lifecycle is proven against the
   ghost model, modulo a small standard-library substrate TCB.
1. **Unverified implementation** (`unverified_rt/`) — a Tokio-based engineering
   runtime that follows the same protocol, but is documented rather than
   machine-checked.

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
│  Implementations                                             │
│                                                              │
│  verified_rt/             Verified implementation            │
│    task.rs                spawn_task_sync worker lifecycle   │
│    lifecycle.rs           runtime refinement proof           │
│    signal_facts.rs        committed-fact wait justification  │
│    vdc.rs                 slot-table shell + reg model       │
│    pool.rs                trusted std thread-pool shell      │
│                                                              │
│  unverified_rt/           Unverified implementation          │
│    versioned_dependency_controller.rs   DashMap-based VDC    │
│    task.rs                              Tokio spawn path     │
│    correspondence.rs                    trust-boundary notes │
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

### Layer 4: Implementations

`verified_rt/` is the verified implementation. Its lifecycle proof checks the
actual runtime shape:

| `verified_rt` step | Ghost step |
|-----------------------------------|-----------------------------------|
| `register_task_bundle_with_state` | `register_task` (produces Permit) |
| `wait_on_prior_handles_untyped` | `all_deps_resolved` justification |
| task body | business logic (orthogonal) |
| `signal_all_next_handles_untyped` | commit-before-signal successor wakeup |

`unverified_rt/` is the unverified Tokio implementation. It uses async tasks,
`DashMap`, and `Arc<Notify>`, so it is documented rather than machine-checked.
See `unverified_rt/correspondence.rs` for its structural correspondence note.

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

### Verified Implementation (`verified_rt/`)

| File | Description |
|------|-------------|
| `task.rs` | `spawn_task_sync` concrete worker path |
| `lifecycle.rs` | end-to-end runtime refinement proof |
| `signal_facts.rs` | committed-fact protocol for waited deps |
| `signal.rs` | one-shot signal primitive |
| `vdc.rs` | slot table plus verified-runtime registration model |
| `pool.rs` | trusted thread-pool shell |

### Unverified Implementation (`unverified_rt/`)

| File | Description |
|------|-------------|
| `versioned_dependency_controller.rs` | DashMap-based dependency tracking |
| `task.rs` | Tokio `spawn_task` path |
| `correspondence.rs` | Structural correspondence and trust-boundary notes |
| `types.rs` | Runtime `ObjId`, `SeqNum`, `TaskID` |

## Trust Boundary

Verified, machine-checked:

- framework boundary and refinement theorems
- protocol commit path (`commit_and_prove`)
- `verified_rt` lifecycle refinement
- `verified_rt` signal-fact wait proof
- `verified_rt` one-shot notify proof

Trusted but acceptable for the verified implementation:

- `verified_rt` standard-library substrate: `thread`, `mpsc`, `RwLock`, `HashMap`
- `verified_rt::task::invoke_task_body`
- `std::hint::spin_loop`

Out of scope for the verified-implementation claim:

- the Tokio implementation in `unverified_rt/`
- `unverified_rt/correspondence.rs`, which documents trust rather than proving it
- the async-only `await_deps_proof` adapter in `sync/pessimistic/runtime.rs`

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
verification results:: 83 verified, 0 errors
```

### Test (Runtime)

```bash
cargo test
```

Expected output: 12 tests passing (9 unit + 3 integration).
