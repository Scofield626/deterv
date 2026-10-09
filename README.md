# DeterV: Verified Deterministic Execution

Formal verification of deterministic concurrent execution using
[Verus](https://github.com/verus-lang/verus), paired with:

- a verified implementation in `verified_rt/`
- an unverified Tokio implementation in `unverified_rt/`

## Overview

Each task declares the objects it will access.
The worker waits for access to all of them, runs the task body, applies its writes, and passes access to successor tasks.
Every declared access advances an object's version, including read-only accesses.

For a completed run, Verus proves that final object versions and completed-task IDs match sequential execution of the registration log.
The final theorem is `VdcState::finish` in [verified_rt/state.rs](verified_rt/state.rs).
Stored-value equality remains a written argument under the [task and storage assumptions](docs/task-semantics.md).
Task bodies must be deterministic and use the supplied interface for all shared-store access.
Storage must return current values and apply writes in order.

## Optimistic prototype

[`OptimisticRuntime`](unverified_rt/optimistic/mod.rs) tracks reads during execution and commits in batch order, retrying stale reads.
It accepts a user-supplied [`CommitStore`](shared/commit_store.rs); `ReadView::get` tracks reads and returns owned values.
It needs no declared access sets and has no Verus proof.
See the [tests](tests/optimistic.rs) for usage and the module documentation for caller assumptions.

If validation accepts a speculative transaction, earlier commits changed none of its observed objects, including absent objects.
Under the callback, storage, and value assumptions, it produces the same result and writes as sequential execution.
Otherwise, its retry observes the correct committed prefix.
This is a written correctness argument, not a Verus proof; sequential comparisons test behavior under these assumptions.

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
The scripts use Rust 1.98.1 to build external dependencies:

```bash
rustup toolchain install 1.98.1
```

### Verify and test

```bash
scripts/verus-check.sh  # Verify the framework and async dependency runtime
scripts/verus-test.sh   # Run verified runtime tests, rejection checks, and mutation checks
cargo test             # Test the unverified Tokio runtime
```

Verification should report zero errors.
The rejection checks confirm that invalid uses fail verification.
The mutation checks confirm that removing or replacing store application breaks the write contract.

Proptest checks the optimistic runtime against input-order sequential execution.

### Benchmark

```bash
scripts/verus-bench.sh --help    # Verified runtime throughput
scripts/verus-compare.sh --help  # Compare both runtimes on the same generated workload
```

Both scripts build optimized binaries and run the actual runtime implementations.
For example:

```bash
scripts/verus-compare.sh --requests 100000 --rates 50000,100000 --dists uniform,zipf-0.9
```

### Optimistic throughput comparison

```bash
cargo run --release --example optimistic -- readers 4 1000 100000 5
cargo run --release --example optimistic -- disjoint 4 1000 100000 5
cargo run --release --example optimistic -- contended 4 1000 100000 5
```

Arguments select workload, workers, task count, CPU iterations per task, and measured rounds.
The program reports accepted tasks per second for each round and the median for each implementation.
Throughput is the number of accepted tasks divided by elapsed batch time; retries consume time but do not increase the task count.
Each timer includes task submission, execution, commit, and result collection.
Task generation, storage initialization, runtime construction, snapshots, correctness checks, and teardown stay outside the timers.
All workload objects start at value 7 before each run.
One untimed batch warms each implementation; measured rounds rotate their execution order and reuse the worker pools.
Every run checks accepted results and final values against an independent sequential reference.

Sequential execution and both runtimes use the same `CommitStore` implementation backed by `DashMap`.
The optimistic runtime owns a fixed worker pool; the unverified pessimistic runtime uses Tokio's blocking pool.
Both pools use the requested worker count.
The pessimistic runtime orders all accesses to the same object, including reads; this affects the shared-reader comparison.
These measurements describe finite batches, not sustained throughput under a stream of arriving tasks.
Compare one worker with several workers on an idle machine, and use repeated runs before drawing performance conclusions.
