# DeterV: Verified Deterministic Execution

Formal verification of deterministic concurrent execution using
[Verus](https://github.com/verus-lang/verus), paired with:

- a verified implementation in `verified_rt/`
- an unverified Tokio implementation in `unverified_rt/`

`verus` is the canonical branch.

## Overview

DeterV proves that concurrent task execution advances every object through
exactly the per-object version sequence induced by the input log, and that
these per-object guarantees compose into equality with a sequential reference
execution. It combines:

1. **Machine-checked proofs** (Verus) — the determinism framework and
   `verified_rt/` runtime refinement are mechanically checked.
1. **Verified implementation** (`verified_rt/`) — a synchronous thread-pool
   runtime whose register→wait→commit→signal lifecycle is proven against the
   ghost model, modulo a small substrate TCB (`docs/verus-tcb.md`).
1. **Unverified implementation** (`unverified_rt/`) — a Tokio-based engineering
   runtime that follows the same protocol, but is documented rather than
   machine-checked.

The top-level result is `theorem_runtime_refines_sequential`
(`verified_rt/state.rs`, anchored on the dispatcher-held terminal write
permits; the supporting refinement lemmas live in
`framework/refinement.rs`): the state harvested from the runtime's terminal
access permits equals `sequential_execution(log)`. The theorem is fully proven
from explicit `requires` premises; the single substantive premise (the
runtime↔log correspondence) and why it is stated rather than derived are
documented precisely in `docs/REFINEMENT_PLAN.md` ("Honesty ledger"). No `assume` or
`external_body` stands in for it.

## Architecture

```
┌──────────────────────────────────────────────────────────────┐
│  Verified Ghost Model (Verus, machine-checked)               │
│                                                              │
│  framework/                 Mechanism-agnostic core          │
│    types.rs                  ObjId, SeqNum, TaskId, DepState │
│    boundary.rs               advance_head, head_version      │
│    concurrent_ghost.rs       AccessPermit, ObjInvariant       │
│    concurrent_boundary.rs    commit_one, commit_effects_conc │
│    concurrent_refinement.rs  batch commit ↔ advance_head     │
│    store.rs                  CommitStore trait + StoreHandle │
│    sequential_model.rs       Transaction, sequential_exec,   │
│                              write_count                     │
│    refinement.rs             abstraction, determinism +      │
│                              runtime-refines-sequential thms │
├──────────────────────────────────────────────────────────────┤
│  Implementations                                             │
│                                                              │
│  verified_rt/             Verified implementation            │
│    task.rs                verified worker lifecycle          │
│                           (joinable + detached spawn)        │
│    authority_protocol.rs  tokenized SM: one-shot per-slot    │
│                           publish/take (deposit/withdraw)    │
│    authority_cell.rs      verified cell: do_publish/do_take  │
│                           over a GhostOneShot phase channel  │
│    signal.rs              TrustedNotify + GhostOneShot       │
│    vdc/                   slot table + registration model    │
│    pool.rs                trusted thread-pool shell          │
│    state.rs               ConcurrentRtState + terminal       │
│                           permits                            │
│    store.rs               InMemoryStore (DashMap)            │
│    direct/                Verus-compiled smoke + benchmarks  │
│                                                              │
│  unverified_rt/           Unverified implementation          │
│    versioned_dependency_controller.rs   DashMap-based VDC    │
│    task.rs                              Tokio spawn path     │
│    correspondence.rs                    trust-boundary notes │
└──────────────────────────────────────────────────────────────┘
```

## How Verification Works

### Layer 1: Per-object commits (machine-checked)

`advance_head` is the spec-level operation describing what a commit does:
it bumps `head[obj]` by +1 for each written object. Each object's version
authority (`GhostVarAuth<SeqNum>`) lives in a per-object `AtomicInvariant`;
a worker's `AccessPermit` (`GhostVar<SeqNum>`) is its exclusive claim on that
version. `commit_effects_concurrent` (`framework/concurrent_boundary.rs`)
applies the physical writes to a user-provided `CommitStore` (trusted) and
advances each written object's authority (verified), one invariant open per
object; `lemma_commit_batch_refines_advance_head` then proves the batch
equals a single `advance_head` step.

### Layer 2: Refinement theorems (machine-checked)

`theorem_deterministic_execution` proves that any `DepState` satisfying
per-object version correctness equals `sequential_execution(log)`.
`lemma_inductive_n_tasks` discharges per-object correctness from a valid
execution trace. On top of these, `theorem_runtime_refines_sequential`
harvests each object's committed version from the dispatcher-held terminal
`AccessPermit`s (certified against the authorities by
`lemma_permits_agree_on_authority`) and concludes equality with the
sequential reference. Its premises are explicit `requires`; see
`docs/REFINEMENT_PLAN.md` for exactly which premise remains an input
assumption and why.

The theorem is exercised on real runtime data: the verified driver
`verified_rt/direct/e2e.rs` runs a concrete three-task log through the
runtime, harvests the terminal permits (`harvest_terminal_permit`), and
instantiates the theorem with every premise discharged by Verus (smoke case
`refinement_e2e`).

### Layer 3: The verified runtime

`verified_rt/` executes the real lifecycle with the ghost state threaded
through it:

| `verified_rt` step | Ghost step |
|-----------------------------------|-----------------------------------|
| `register_task_concurrent` | mint per-slot SM tokens, allocate authority cells |
| `wait_and_take` (per prior cell) | verified `do_take`: withdraw predecessor's permit |
| Task semantics | deterministic bodies, faithful storage, no captured backend aliases; see [contract](docs/task-semantics.md) |
| `commit_effects_concurrent` | store.apply (trusted) + per-object ghost commits (verified) |
| `publish_successor_cells` | verified `do_publish`: deposit advanced permits |

Cross-thread permit transfer is specified by the `AuthorityProtocol`
tokenized state machine (one-shot deposit/withdraw per `(obj, version)`
slot) and executed by verified `do_publish`/`do_take`; the only trusted
link on the handoff path is the `GhostOneShot` one-token relay in
`signal.rs` (its `wait` holds the single `Tracked::assume_new` on that
path; the only other one sits inside the trusted `StoreHandle::apply`
body, minting the `StoreWitness`).

`unverified_rt/` is the unverified Tokio implementation (async tasks,
`DashMap`, `Arc<Notify>`); see `unverified_rt/correspondence.rs` for its
structural correspondence note.

## Trust Boundary

The complete, per-item trusted computing base is inventoried in
`docs/verus-tcb.md`. In summary:

- substrate: `crossbeam-channel` + `std::thread` (pool), `Mutex`/`Condvar`
  (signals), `DashMap` (slot table), the in-memory `CommitStore`
- `StoreHandle::apply`/`read` — the physical store effect itself is trusted;
  `apply` returns a trusted `StoreWitness` reflecting the written values into
  the proof, which makes the physical write load-bearing for verification
  (`commit_effects_concurrent` cannot return without it). The end-to-end
  refinement theorems speak about versions; the value-level analogue
  (`framework/value_refinement.rs::theorem_store_determinism`) is verified at
  spec level, with its runtime carrier documented as future work
  (`docs/value-refinement-design.md` §8)
- `TrustedVdc` registration primitives (`external_body` with stated
  postconditions) and its `uninterp` registered view
- `reject_access` (unconditionally panics on an invalid access)
- `GhostOneShot::{send,wait}` — the one-token cross-thread relay
- the `external_body` bench/smoke harness drivers in `verified_rt/direct/`

## Key Documents

- `docs/REFINEMENT_PLAN.md` — the refinement-mechanization plan and the
  honesty ledger (what is mechanized vs. what remains an explicit premise);
  read this first
- `docs/option-b-progress.md` — the verified permit-handoff retrofit
  (Option B) and its outcome
- `docs/verus-tcb.md` — the TCB inventory
- `docs/archive/` — superseded design notes

## Running Verification

### Prerequisites

Install Verus from [releases](https://github.com/verus-lang/verus/releases):

```bash
wget https://github.com/verus-lang/verus/releases/latest/download/verus-x86_64-linux.zip
unzip verus-x86_64-linux.zip
```

External crates (`dashmap`, `crossbeam-channel`, `tokio`) are built as rlibs
with the Verus-matching toolchain automatically by `scripts/verus-common.sh`.

### Verify (Verus)

```bash
scripts/verus-check.sh
```

Expected output:

```text
verification results:: 104 verified, 0 errors
```

### Test (Runtime)

```bash
cargo test          # Cargo mirror + unverified runtime tests
scripts/verus-test.sh   # smoke suite against the real Verus-compiled verified_rt
```

### Benchmark

```bash
scripts/verus-bench.sh     # direct throughput of the verified runtime
scripts/verus-compare.sh   # head-to-head: verified vs unverified (tokio)
```

`verus-compare.sh` compiles both real runtimes into one Verus-built binary
and replays the same pre-generated open-loop Poisson workload (uniform +
zipfian, calibrated per-task work) through each, reporting throughput and
coordinated-omission-free tail latencies. Dependency rlibs are built
`--release` and the binary at `opt-level=3`; benchmarking a debug build
understates throughput by ~4-5x.

```bash
scripts/verus-compare.sh --requests 100000 --rates 50000,100000 --dists uniform,zipf-0.9
```

The Cargo benchmark (`cargo bench --bench throughput`) remains as a fast
plain-Rust control path; it is not the direct measurement path for
`verified_rt`.
