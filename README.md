# DeterV: Verified Deterministic Execution

Formal verification of deterministic concurrent execution using
[Verus](https://github.com/verus-lang/verus), paired with:

- a verified dependency runtime in `verified_rt/`
- a verified optimistic runtime in `verified_optimistic_rt/`
- an unverified Tokio implementation in `unverified_rt/`

## Overview

In the dependency runtime, each task declares the objects it will access.
The worker waits for access to all of them, runs the task body, applies its writes, and passes access to successor tasks.
Every declared access advances an object's version, including read-only accesses.

For a completed run, Verus proves that final object versions and completed-task IDs match sequential execution of the registration log.
The final theorem is `VdcState::finish` in [verified_rt/state.rs](verified_rt/state.rs).
Stored-value equality remains a written argument under the [task and storage assumptions](docs/task-semantics.md).
Task bodies must be deterministic and use the supplied interface for all shared-store access.
Storage must return current values and apply writes in order.

## Optimistic runtimes

[`run_epoch`](verified_optimistic_rt/mod.rs) speculates concurrently, then validates and commits transactions in input order.
Speculation records each read and its version, and buffers writes.
Validation compares every recorded version with the current storage version.
Only writes advance versions, so read-only transactions never cause a retry.
If validation fails, the runtime retries the transaction once against the current store state; Verus proves that the retry's reads match that state.
Commit applies the writes before the runtime proceeds to the next transaction.
Storage implements [`VersionedCommitStore`](shared/commit_store.rs), which extends `CommitStore` with version operations under the same trust.
Verus relies on the storage contracts without checking the implementation; [`InMemoryVersionedStore<V>`](verified_optimistic_rt/store.rs) keeps each object's value and version in one entry of a sharded `HashMap`.
Version reads and writes during commit take `&mut self`, so the store skips its shard locks while the coordinator owns it.
Callers pass storage to `run_epoch` as `StoreHandle<S, Versioned>`; only the runtime can write through this handle.
To run another epoch on the same storage, call `clear_versions` on the returned store; it keeps values and returns every object to the initial version.
A successful `EpochOutput` proves callback completion, final storage values from the committed writes, and final-version equality with its committed transaction log, including tasks with no accesses.
It also proves that each committed read observed the value left by earlier commits.
Equality with serial callback results also requires deterministic callbacks; eventual completion remains outside the verified guarantees.
See the [optimistic task contract](docs/task-semantics.md#optimistic-epochs) and [verified tests](tests/verified_runtime/optimistic.rs).

[`OptimisticRuntime`](unverified_rt/optimistic/mod.rs) tracks reads during execution and commits in batch order, retrying stale reads.
It accepts a user-supplied [`VersionedCommitStore`](shared/commit_store.rs); `ReadView::get` records each read with its storage version and returns owned values.
It needs no declared access sets and has no Verus proof.
See the [tests](tests/optimistic.rs) for usage and the module documentation for caller assumptions.

## Architecture

```text
framework/                 Models and shared verification code
  types.rs                 Object, version, and task types
  spec/                    Sequential reference model
    versions.rs            Version lookup and advancement
    sequential.rs          Task log, access counts, and sequential execution
  gsm.rs                   Object-version state machine
  permissions.rs           Exclusive permits
  store.rs                 Store interface and task access checks
  commit.rs                Apply writes and advance versions
  refinement.rs            Prove final versions and completion match the model
verified_rt/               Async dependency runtime and its proofs
verified_optimistic_rt/     Optimistic epochs and their proofs
unverified_rt/             Unverified Tokio runtime
shared/                    Store interface, worker pool, and hasher
tests/                     Runtime tests and proof checks
  support/                 Setup used by tests and benchmarks
benches/                   Benchmarks for both runtimes
  support/                 Workload generation, timing, and scheduling
```

`lib.rs` is the Cargo entry point; `verify.rs` is the Verus entry point.
See [repository organization](docs/architecture.md) for the detailed file map.

## How Verification Works

A permit gives one task exclusive access to one object at a specific version.
The worker holds every declared permit through task execution, write application, and version advancement.
Each object advances separately; there is no atomic whole-task commit.
The verified handoff protocol passes each permit to its next owner.

Both verified runtimes require matching storage application evidence before releasing advanced permits.
`CommittedEffects` binds that evidence to the intended store, task, ordered writes, and input permits.

`VdcState` records registrations and successful task completions in proof-only state, which is removed from the compiled program.
After registration closes, successful joins and collection of the final permits provide the evidence required by `finish`.
The proof connects each final version to the log's access count, then to the sequential model.
Tasks with no declared accesses still need completion evidence.

The [refinement test](tests/verified_runtime/refinement.rs) verifies this path for arbitrary-length access chains and a task with no accesses.
The guarantee concerns completed runs; it does not prove that every task eventually completes.

## Trust Boundary

Verified code relies on trusted implementations of Tokio scheduling, async signals, concurrent map operations, and store reads and writes.
Some test and benchmark setup also remains outside verification.
The [trusted-code inventory](docs/verus-tcb.md) lists the exact boundaries.

Verus checks declared-access restrictions and the permit protocol.
It does not prove that arbitrary task bodies are deterministic or that they avoid other ways to access shared store state.
Those requirements are stated in the [task contract](docs/task-semantics.md).
The separate `unverified_rt/` implementation has no machine-checked connection to this runtime's proof.

This draft uses verified async dependency waits with worker-local Tokio executors.
Task bodies retain their synchronous callback API.
See the [async experiment](docs/design.md#async-experiment) for compiler limitations, retained channels, and the performance gap against the unverified runtime.

## Key Documents

- [Design](docs/design.md) — permits, task execution, and the proof structure.
- [Task contract](docs/task-semantics.md) — task and storage assumptions.
- [Refinement plan](docs/refinement-plan.md) — proof scope and current status.
- [Repository organization](docs/architecture.md) — source layout, tests, and benchmarks.
- [Trusted-code inventory](docs/verus-tcb.md) — operations whose behavior the proofs assume.
- [Documentation index](docs/README.md) — all guides and historical notes.

## Running Verification

### Prerequisites

Install [Verus 0.2026.10.04.426d8b0](https://github.com/verus-lang/verus/releases/tag/release/0.2026.10.04.426d8b0) and make `verus` available on your `PATH`.
Alternatively, set `VERUS` to its executable path.
The mutation checks also require GNU `patch`.
The scripts use Rust 1.98.1 to build external dependencies:

```bash
rustup toolchain install 1.98.1
```

### Verify and test

```bash
scripts/verus-check.sh  # Verify the framework and both verified runtimes
scripts/verus-test.sh   # Run verified runtime tests, rejection checks, and mutation checks
cargo test             # Test the unverified Tokio runtime
```

Verification should report zero errors.
The rejection checks confirm that invalid uses fail verification.
The mutation checks reject omitted, substituted, or late store application and callers that rely only on version advancement.

### Benchmark

```bash
scripts/verus-bench.sh --help    # Verified runtime throughput
scripts/verus-compare.sh --help  # Compare pessimistic and optimistic runtimes
```

Both scripts build optimized binaries and run the actual runtime implementations.
For example:

```bash
scripts/verus-compare.sh --requests 100000 --rates 50000,100000 --dists uniform,zipf-0.9
```

The comparison retains the paper benchmark settings: 16 workers, a 10M keyspace, 50 µs calibrated work, and uniform/Zipf access distributions.
It reuses the generated requests, Poisson arrival schedule, throughput calculation, and sampled latency percentiles across all four runtimes.
Pessimistic dependency tables reserve capacity before timing starts.
The verified controller reserves one entry per touched object; the unverified controller reserves one per generated access to allow pending versions.
Initial table allocation is excluded from throughput and latency; task submission, execution, and dependency operations remain timed.
`verified` and `unverified` select the existing pessimistic runners; `verified-optimistic` and `unverified-optimistic` select the optimistic runners.
All four run by default.
To compare only the optimistic implementations:

```bash
scripts/verus-compare.sh --runtimes verified-optimistic,unverified-optimistic
scripts/verus-compare.sh --runtimes verified-optimistic,unverified-optimistic --epoch-sizes 1000
```

Use `--objs-per-req` to vary transaction width, as in the paper experiments.
`--epoch-sizes` lists the maximum requests per optimistic epoch; the default sweeps 1,000, 10,000, and 100,000.
Pessimistic runtimes run once per offered rate, because epoch size does not affect them.
Set an epoch size equal to `--requests` to run one epoch per round.
Epochs run in input order and reuse the worker pool and storage; the last epoch can be shorter.
`run_epoch` takes a fixed batch, so each epoch starts after its last request arrives.
Both optimistic runners use `InMemoryVersionedStore`, with capacity reserved for the workload's touched objects.
Between epochs, the verified runner calls `clear_versions`, which keeps values and resets versions as `run_epoch` requires.
Both runners make the same storage calls to validate and commit each transaction.
Read/write markers represent the generated key accesses for validation and retries; the benchmark has no application payload.
Throughput includes validation, retries, and commits.
Latency runs from scheduled arrival until the request's epoch returns results.
It includes waiting for the batch, speculation, validation, retries, and commit.
