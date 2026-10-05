# DeterV: Verified Deterministic Execution

Formal verification of deterministic concurrent execution using
[Verus](https://github.com/verus-lang/verus), paired with:

- a verified implementation in `verified_rt/`
- an unverified Tokio implementation in `unverified_rt/`

`verus` is the canonical branch.

## Overview

DeterV's synchronous runtime checks exclusive access ordering and proves that
its harvested versions and completed-task IDs equal a sequential reference
execution. The public theorem is `TrustedVdcState::finish` in
`verified_rt/state.rs`. The existing controller state constructs the erased registration log,
derives per-object access counts, and retains successful completion evidence;
callers do not supply the substantive runtime-to-log correspondence as a premise.

Final **store-value** equality additionally relies on deterministic task bodies,
faithful storage, and full access-footprint/no-bypass assumptions. The
[equal-input induction](docs/task-semantics.md) is verified conditionally in Verus.
Its connection to actual callback reads and storage remains a written argument.
The separate Tokio implementation is unverified.

## Architecture

```
┌──────────────────────────────────────────────────────────────┐
│  Verified Ghost Model (Verus, machine-checked)               │
│                                                              │
│  framework/                 Mechanism-agnostic core          │
│    types.rs                  ObjId, SeqNum, TaskId            │
│    spec/versions.rs          advance_head, head_version      │
│    permissions.rs            AccessPermit, ObjInvariant       │
│    commit.rs                 commit_one, commit_effects_conc │
│    store.rs                  CommitStore trait + StoreHandle │
│    spec/sequential.rs        Transaction, sequential_exec,   │
│                              access_count                     │
│    refinement.rs             version equality and           │
│                              conditional value induction    │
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
│                                                              │
│  unverified_rt/           Unverified implementation          │
│    versioned_dependency_controller.rs   DashMap-based VDC    │
│    task.rs                              Tokio spawn path     │
└──────────────────────────────────────────────────────────────┘
```

Tests, benchmarks, and shared support live outside the runtime directories:

| Location | Purpose |
|---|---|
| `shared/fxhash.rs` | Plain-Rust hasher used by both runtimes |
| `tests/*.rs` | Cargo tests of the Tokio runtime |
| `tests/verified_runtime/` | Tests of the synchronous runtime and the verified refinement loop |
| `tests/verus/` | Positive controls and expected verification failures |
| `benches/verified/` | Benchmarks that execute the actual runtimes |
| `harness/runtime.rs` | Shared test and benchmark setup |

`lib.rs` is the Cargo entry point; `verify.rs` is the Verus library entry point.
Tests and benchmarks are separate crate roots, with build outputs under `target/`.
See [repository organization](docs/architecture.md) for the directory map and build commands, and [the design book](docs/design.md) for the design.

## How Verification Works

### Layer 1: Per-object commits (machine-checked)

`advance_head` increments the version of every accessed object, including read-only
accesses. Each object's authority lives in an `AtomicInvariant`; its `AccessPermit`
is an exclusive access capability. The worker acquires every declared permit,
checks reads and returned writes against that set, applies physical effects, and
advances each permit before publication. The `StoreWitness` ties the verified
commit to the supplied writes. Invariants open separately, not as an atomic batch.

### Layer 2: Runtime refinement (machine-checked)

`TrustedVdcState` owns registered versions, the erased log, and completion IDs.
Both spawn variants update that log in their shared checked registration path.
`TaskHandle::join_with_state` records successful worker completion, including for
empty-footprint tasks. After closing registration and harvesting terminal permits,
`TrustedVdcState::finish` derives equality with `sequential_execution` for the
recorded log. Its reference state contains versions and task IDs, not store values.

The verified loop driver in `tests/verified_runtime/refinement.rs` exercises this API on
arbitrary-length access chains plus an empty-footprint task. Compiled smoke runs
cover both nonempty and empty-footprint-only cases. See the
[trust inventory](docs/verus-tcb.md).

### Layer 3: The verified runtime

`verified_rt/` executes the real lifecycle with the ghost state threaded
through it:

| `verified_rt` step | Ghost step |
|-----------------------------------|-----------------------------------|
| `register_task_concurrent` | mint per-slot SM tokens, allocate authority cells |
| `wait_and_take` (per prior cell) | verified `do_take`: withdraw predecessor's permit |
| Task semantics | deterministic bodies, faithful storage, no access through captured references to shared store state; see [contract](docs/task-semantics.md) |
| `commit_effects_concurrent` | store.apply (trusted) + per-object ghost commits (verified) |
| `publish_successor_cells` | verified `do_publish`: deposit advanced permits |

Cross-thread permit transfer is specified by the `AuthorityProtocol`
tokenized state machine (one-shot deposit/withdraw per `(obj, version)`
slot) and executed by verified `do_publish`/`do_take`; the only trusted
link on the handoff path is the `GhostOneShot` one-token relay in
`signal.rs` (its `wait` transports the linear phase token). Controller construction
and store application also mint erased state at documented trusted boundaries.

`unverified_rt/` is the unverified Tokio implementation (async tasks,
`DashMap`, `Arc<Notify>`); see [the unverified runtime notes](docs/unverified-runtime.md) for its
structural correspondence note.

## Trust Boundary

The complete, per-item trusted computing base is inventoried in
`docs/verus-tcb.md`. In summary:

- substrate: `crossbeam-channel` + `std::thread` (pool), `Mutex`/`Condvar`
  (signals), `DashMap` (slot table), the in-memory `CommitStore`
- `StoreHandle::apply`/`read` — the physical store effect itself is trusted;
  `apply` returns a trusted `StoreWitness` reflecting the written values into
  the proof, which makes the physical write load-bearing for verification
  (`commit_effects_concurrent` cannot substitute an unrelated witness or apply
  an empty batch). The checked theorem concerns versions and completion;
  [value determinism](docs/task-semantics.md) has explicit additional assumptions
- `TrustedVdc` primitives: stable controller identity, one exclusively owned
  history, bounded allocation, cell/token routing, and one-time terminal extraction
- `reject_access` (unconditionally panics on an invalid access)
- `GhostOneShot::{send,wait}` — the one-token cross-thread relay
- the `external_body` setup in `harness/runtime.rs` and test/benchmark drivers

## Key Documents

- [Design book](docs/design.md)
- [Documentation index](docs/README.md)
- [Repository organization](docs/architecture.md)
- `docs/task-semantics.md` — task/store assumptions and conditional value argument
- `docs/archive/REFINEMENT_PLAN.md` — historical mechanization plan
- `docs/archive/option-b-progress.md` — the verified permit-handoff retrofit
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
scripts/verus-negative-tests.sh
scripts/verus-mutation-tests.sh
```

Expected output:

```text
verification results:: 93 verified, 0 errors
```

### Test (Runtime)

```bash
cargo test          # unverified runtime tests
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

The former Cargo runtime mirrors have been removed.
Runtime tests and benchmarks exercise the actual implementations through the scripts above.
