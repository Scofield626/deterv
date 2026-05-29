# DeterV: Verified Deterministic Execution

Formal verification of deterministic concurrent execution using
[Verus](https://github.com/verus-lang/verus), paired with:

- a verified implementation in `verified_rt/`
- an unverified Tokio implementation in `unverified_rt/`

## Overview

DeterV proves that concurrent task execution produces the same result as
sequential execution, regardless of scheduling order. It combines:

1. **Machine-checked proofs** (Verus) — the determinism framework and
   `verified_rt/` runtime refinement are mechanically checked.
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
│  framework/                 Mechanism-agnostic core          │
│    types.rs                  ObjId, SeqNum, TaskId           │
│    ghost_state.rs            DepState (spec-level target)    │
│    boundary.rs               advance_head + commutativity    │
│    concurrent_ghost.rs       WritePermit, ObjInvariant       │
│    concurrent_boundary.rs    commit_one, commit_effects_conc │
│    concurrent_refinement.rs  WritePermitList ↔ advance_head  │
│    store.rs                  CommitStore trait + StoreHandle  │
│    sequential_model.rs       Transaction, sequential_exec    │
│    refinement.rs             Abstraction, determinism theorem │
├──────────────────────────────────────────────────────────────┤
│  Implementations                                             │
│                                                              │
│  verified_rt/             Verified implementation            │
│    task.rs                spawn_task_verified worker lifecycle │
│    lifecycle.rs           runtime refinement proof           │
│    signal_facts.rs        committed-fact wait justification  │
│    vdc/                   slot-table shell + reg model       │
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

The verification is structured in three layers, each building on the one below:

### Layer 1: Framework Core (machine-checked)

`advance_head` is the spec-level operation describing what a commit does:
it bumps `head[obj]` by +1 for each written object. The per-object ghost
mechanism uses `WritePermit` tokens and `ObjInvariant` (per-object
`AtomicInvariant`) so workers writing disjoint objects commit independently
with no shared mutable access.

`commit_effects_concurrent` is the exec-level entry point — it applies
writes to a user-provided `CommitStore` (runtime, trusted) and advances
per-object write permits (ghost, verified) in a single call:

```rust
fn commit_effects_concurrent<S: CommitStore>(
    store: &StoreHandle<S, ReadWrite>,
    task_id: u64,
    writes: &Vec<(ObjId, S::Value)>,
    Tracked(invariants): Tracked<Seq<ObjInvariant>>,
    permits: WritePermitList,
) -> (result: WritePermitList)
    requires permits.wf(), permits.no_overflow(),
             write_permits_match_invariants(invariants, permits),
    ensures  forall|obj| permits.objs().contains(obj) ==>
                 result.versions()[obj] == permits.versions()[obj].next_spec(),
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
N-task lemma, so the theorem applies to arbitrary executions.

A refinement lemma bridges per-object write permit advances to the
spec-level `advance_head`:

```rust
proof fn lemma_advance_write_permits_refines_head(permits: WritePermitList)
    ensures
        advance_write_permit_versions(permits) == advance_head(permits.versions(), permits.objs()),
```

Schedule independence is proved by `lemma_advance_head_commutes`: disjoint
write sets commute under `advance_head`, so independent tasks can execute in
any order.

### Layer 3: Implementations

`verified_rt/` is the verified implementation. Its lifecycle proof checks the
actual runtime shape:

| `verified_rt` step | Ghost step |
|-----------------------------------|-----------------------------------|
| `register_task_concurrent` | Distribute `WritePermit` tokens from pool |
| `wait_on_prior_handles_untyped` | Signal wait (write permits available) |
| `invoke_task_body(&store, body)` | Pure computation (ReadOnly store view) |
| `commit_effects_concurrent` | store.apply + per-object ghost commits |
| `notify_successors_untyped` | Transfer advanced write permits |

`unverified_rt/` is the unverified Tokio implementation. It uses async tasks,
`DashMap`, and `Arc<Notify>`, so it is documented rather than machine-checked.
See `unverified_rt/correspondence.rs` for its structural correspondence note.

## Files

### Framework (`framework/`)

| File | Description |
|------|-------------|
| `types.rs` | `ObjId`, `SeqNum`, `TaskId`, `INITIAL_VERSION` |
| `ghost_state.rs` | `DepState` — spec-level abstraction target |
| `boundary.rs` | `advance_head`, `head_version`, `lemma_advance_head_commutes` |
| `concurrent_ghost.rs` | `WritePermit`, `ObjInvariant`, `WritePermitList` |
| `concurrent_boundary.rs` | `commit_one`, `commit_effects_concurrent` |
| `concurrent_refinement.rs` | `lemma_advance_write_permits_refines_head` |
| `store.rs` | `CommitStore` trait, `StoreHandle<S, Mode>` |
| `sequential_model.rs` | `Transaction`, `ExecutionState`, `sequential_execution` |
| `refinement.rs` | Abstraction, lifting, determinism theorem, inductive N-task lemma |

### Verified Implementation (`verified_rt/`)

| File | Description |
|------|-------------|
| `task.rs` | joinable + detached verified worker paths |
| `lifecycle.rs` | end-to-end runtime refinement proof |
| `signal_facts.rs` | committed-fact protocol for waited deps |
| `signal.rs` | one-shot signal primitive |
| `vdc/` | slot table plus verified-runtime registration model |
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

- framework boundary specs and refinement theorems
- per-object concurrent commit (`commit_one`, `commit_effects_concurrent`)
- `verified_rt` lifecycle refinement
- `verified_rt` signal-fact wait proof

Trusted but acceptable for the verified implementation:

- `verified_rt` substrate: `crossbeam-channel`, `DashMap`, `std::sync`, `std::thread`
- `verified_rt::task::invoke_task_body`
- `CommitStore` trait (user-provided store)

Out of scope for the verified-implementation claim:

- the Tokio implementation in `unverified_rt/`
- `unverified_rt/correspondence.rs`, which documents trust rather than proving it

## Running Verification

### Prerequisites

Install Verus from [releases](https://github.com/verus-lang/verus/releases):

```bash
wget https://github.com/verus-lang/verus/releases/latest/download/verus-x86_64-linux.zip
unzip verus-x86_64-linux.zip
```

### Verify (Verus)

```bash
scripts/verus-check.sh
```

Expected output:

```text
verification results:: 83 verified, 0 errors
```

### Test (Runtime)

```bash
cargo test
```

Expected output: 23 tests passing.

### Test (Direct Verified Runtime)

Run a smoke suite against the real `verified_rt` implementation compiled by
Verus:

```bash
scripts/verus-test.sh
```

This uses a Verus-compiled binary (`verified_smoke.rs`) rather than the Cargo
mirror tests.

### Benchmark (Direct Verified Runtime)

Run a direct throughput measurement against the real verified runtime:

```bash
scripts/verus-bench.sh
```

Useful flags:

```bash
scripts/verus-bench.sh --workers 4 --requests 30 --objs-per-req 2 --obj-store-size 10000 --rounds 3 --seed 7
```

The direct benchmark defaults are intentionally conservative. Larger or wider
workloads currently risk stalling the direct verified runtime, so scale them up
gradually.

### Benchmark (Mirror / Control)

The Cargo benchmark remains useful as a fast control path and for side-by-side
variant comparisons:

```bash
cargo bench --bench throughput
```

This benchmark uses plain-Rust mirrors and controls in `benches/throughput.rs`;
it is not the direct measurement path for `verified_rt`.
