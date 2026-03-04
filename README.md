# Verified Deterministic Execution Framework

Formal verification of deterministic concurrent execution using
[Verus](https://github.com/verus-lang/verus).

## Overview

A two-layer architecture proving that concurrent task execution refines
sequential log execution:

1. **Framework** (`framework/`, reusable, mechanism-agnostic) — ghost types,
   boundary contract, sequential reference model, refinement theorem.
1. **Concrete implementations** (`sync/`) — plain tracked ghost structs,
   tokenized state machine, and pessimistic scheduling with trusted runtime
   adapters.

The central result is the **determinism theorem**: any complete concurrent
execution that satisfies per-object version correctness produces the same
final state as the sequential reference model.

## Files

### Framework (`framework/`)

| File | Description |
|------|-------------|
| `framework/types.rs` | `ObjId`, `SeqNum`, `TaskId` |
| `framework/ghost_state.rs` | `DepState`, `Permit`, `resolved`, `all_deps_resolved` |
| `framework/boundary.rs` | `commit_effects` contract + monotonicity lemmas |
| `framework/sequential_model.rs` | `Transaction`, `ExecutionState`, `sequential_execution` |
| `framework/refinement.rs` | Abstraction (direct projection), lifting lemma, determinism theorem |

### Concrete Implementations (`sync/`)

| Directory | Description |
|-----------|-------------|
| `sync/tracked/` | Plain `tracked` ghost struct implementation |
| `sync/tokenized/` | `tokenized_state_machine` (`CommitSM`) |
| `sync/pessimistic/` | Permit construction, lifecycle, runtime adapters, harness |

## Key Properties

### Boundary Contract

```rust
pub proof fn commit_effects(tracked dep_state: &mut DepState, tracked permit: Permit)
    requires
        all_deps_resolved(*old(dep_state), permit),
        !old(dep_state).completed_tasks.contains(permit.task_id),
    ensures
        dep_state.head == advance_head(old(dep_state).head, permit.writes),
        dep_state.completed_tasks == old(dep_state).completed_tasks.insert(permit.task_id),
```

### Determinism Theorem

```rust
pub proof fn theorem_deterministic_execution(dep_state: DepState, log: Seq<Transaction>)
    requires
        log_well_formed(log),
        dep_state.completed_tasks == log_task_ids(log),
        forall|obj: ObjId| per_object_version_correct(dep_state, log, obj),
    ensures
        abstraction(dep_state) == sequential_execution(log),
```

## Trust Boundary

| Verified (framework) | Trusted (concrete impl) |
|-----------------------|-------------------------|
| `DepState`, `Permit` types | Permit construction (`mint_permit`) |
| `resolved`, `all_deps_resolved` | Runtime await/notify |
| `commit_effects` pre/post | Schedule ordering discipline |
| Monotonicity lemmas | |
| Inductive chain lemma | |
| Lifting lemma | |
| Determinism theorem | |

## Running Verification

### Prerequisites

Install Verus from [releases](https://github.com/verus-lang/verus/releases):

```bash
wget https://github.com/verus-lang/verus/releases/latest/download/verus-x86_64-linux.zip
unzip verus-x86_64-linux.zip
```

### Run

```bash
verus --crate-type lib mod.rs
```

### Expected Output

```text
verification results:: 29 verified, 0 errors
```
