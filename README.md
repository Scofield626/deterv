# DeterV: Verified Deterministic Execution

DeterV is a framework for verifying deterministic concurrent execution with [Verus](https://github.com/verus-lang/verus).
The verification target is agreement with sequential execution of a fixed task order, even when tasks run concurrently.
The repository includes shared models and proof components, two verified runtimes, and unverified implementations for testing and comparison.

## Overview

The shared framework in [`framework/`](framework/) defines object versions, storage contracts, and a sequential reference model.
Each verified runtime connects its execution protocol to that model.
The runtimes use different rules to preserve the task order:

| Strategy | Execution rule | Verified implementation | Unverified implementation |
|---|---|---|---|
| Dependency (pessimistic) | Declare accesses and wait for earlier tasks that access the same objects. | [`verified_rt/`](verified_rt/) | [`unverified_rt/`](unverified_rt/) |
| Optimistic epochs | Record reads during speculation, then validate, retry if needed, and commit in input order. | [`verified_optimistic_rt/`](verified_optimistic_rt/) | [`unverified_rt/optimistic/`](unverified_rt/optimistic/) |

Their verified guarantees differ, as described below.
Equality with sequential task results also requires deterministic task bodies and the [task and storage assumptions](docs/task-semantics.md).
Neither runtime's proof establishes eventual completion.

### Dependency runtime

In the dependency runtime, each task declares the objects it will access.
The worker waits for access to all of them, runs the task body, applies its writes, and passes access to successor tasks.
Every declared access advances an object's version, including read-only accesses.

For a completed run, Verus proves that final object versions and completed-task IDs match sequential execution of the registration log.
The final theorem is `VdcState::finish` in [verified_rt/state.rs](verified_rt/state.rs).
Stored-value equality remains a written argument under the [task and storage assumptions](docs/task-semantics.md).
Task bodies must be deterministic and use the supplied interface for all shared-store access.
Storage must return current values and apply writes in order.

### Optimistic runtime

[`run_epoch`](verified_optimistic_rt/mod.rs) speculates concurrently, then validates and commits transactions in input order.
Speculation records each read and its version, and buffers writes.
Validation compares every recorded version with the current storage version.
Only writes advance versions, so read-only transactions never cause a retry.
If validation fails, the runtime retries the transaction once against the current store state; Verus proves that the retry's reads match that state.
Commit applies the writes before the runtime proceeds to the next transaction.

Storage implements [`VersionedCommitStore`](shared/commit_store.rs), which extends `CommitStore` with version operations under the same trust.
Verus relies on the storage contracts without checking the implementation.
[`InMemoryVersionedStore<V>`](verified_optimistic_rt/store.rs) provides an in-memory implementation.
Callers pass storage to `run_epoch` as `StoreHandle<S, Versioned>`; only the runtime can write through this handle.
To run another epoch on the same storage, call `clear_versions` on the returned store; it keeps values and returns every object to the initial version.

A successful `EpochOutput` proves callback completion, final storage values from the committed writes, and final-version equality with its committed transaction log, including tasks with no accesses.
It also proves that each committed read observed the value left by earlier commits.
Equality with serial callback results also requires deterministic callbacks; eventual completion remains outside the verified guarantees.
See the [optimistic task contract](docs/task-semantics.md#optimistic-epochs) and [verified tests](tests/verified_runtime/optimistic.rs).

### Unverified runtimes

The Tokio dependency runtime in [`unverified_rt/`](unverified_rt/) waits for declared dependencies before executing each task.
It uses notifications without the verified runtime's permits or completion evidence.

[`OptimisticRuntime`](unverified_rt/optimistic/mod.rs) tracks reads during execution and commits in batch order, retrying stale reads.
It accepts a user-supplied [`VersionedCommitStore`](shared/commit_store.rs); `ReadView::get` records each read with its storage version and returns owned values.
It needs no declared access sets and has no Verus proof.
See the [tests](tests/optimistic.rs) for usage and the module documentation for caller assumptions.

The repository also includes an unverified [Aptos Block-STM integration](docs/unverified-runtime.md#block-stm-transaction-interface).
It reads published speculative versions while transactions execute, unlike the optimistic epoch runtime, which finishes initial speculation before committing.
These unverified implementations have no machine-checked connection to the verified runtimes' proofs.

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
unverified_rt/             Unverified dependency, optimistic, and Block-STM runtimes
shared/                    Store interface, worker pool, and hasher
tests/                     Runtime tests and proof checks
  support/                 Setup used by tests and benchmarks
benches/                   Verified and unverified runtime comparisons
  support/                 Workload generation, timing, and scheduling
```

`lib.rs` is the Cargo entry point; `verify.rs` is the Verus entry point.
See [repository organization](docs/architecture.md) for the detailed file map.

## How Verification Works

Both verified runtimes use the framework's object-version types, storage contracts, and sequential reference model.
Their execution proofs reflect their different scheduling and version rules.
The dependency runtime advances versions for every declared access; the optimistic runtime advances them only for writes.

A permit gives one task exclusive access to one object at a specific version.
In the dependency runtime, the worker holds every declared permit through task execution, write application, and version advancement.
Each object advances separately; there is no atomic whole-task commit.
The verified handoff protocol passes each permit to its next owner.

The dependency runtime requires matching storage application evidence before releasing advanced permits.
`CommittedEffects` binds that evidence to the intended store, task, ordered writes, and input permits.

`VdcState` records registrations and successful task completions in proof-only state, which is removed from the compiled program.
After registration closes, successful joins and collection of the final permits provide the evidence required by `finish`.
The proof connects each final version to the log's access count, then to the sequential model.
Tasks with no declared accesses still need completion evidence.

The [refinement test](tests/verified_runtime/refinement.rs) verifies this path for arbitrary-length access chains and a task with no accesses.
The guarantee concerns completed runs; it does not prove that every task eventually completes.

The optimistic runtime instead validates recorded read versions and applies writes through versioned storage under the coordinator's exclusive ownership.
Its epoch proof connects committed reads and writes, callback completion, and final versions to the committed transaction log.

## Trust Boundary

Verified code relies on trusted implementations of Tokio scheduling, async signals, concurrent map operations, and store reads and writes.
Some test and benchmark setup also remains outside verification.
The [trusted-code inventory](docs/verus-tcb.md) lists the exact boundaries.

Verus checks declared-access restrictions and the permit protocol in the dependency runtime.
In the optimistic runtime, it checks read validation and ordered commits.
It does not prove that arbitrary task bodies are deterministic or that they avoid other ways to access shared store state.
Those requirements are stated in the [task contract](docs/task-semantics.md).

The verified dependency runtime uses async dependency waits with worker-local Tokio executors.
Task bodies retain their synchronous callback API.
See the [dependency runtime design](docs/design.md#example-pessimistic-verified-runtime) for the permit-transfer protocol and task lifecycle.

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

Cargo builds enable the unverified Block-STM integration by default.
Initialize its pinned source before running `cargo test`:

```bash
git submodule update --init --depth 1
```

Use `cargo test --no-default-features` to test without the Aptos source.

### Verify and test

```bash
scripts/verus-check.sh  # Verify the framework and both verified runtimes
scripts/verus-test.sh   # Run verified runtime tests, rejection checks, and mutation checks
cargo test             # Test the unverified runtimes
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
