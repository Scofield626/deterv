# DeterV: Verified Deterministic Execution

DeterV is a framework for verifying deterministic concurrent execution with [Verus](https://github.com/verus-lang/verus).
The verification target is agreement with sequential execution of a fixed task order, even when tasks run concurrently.

## Overview

The shared framework defines object versions, storage contracts, and a sequential reference model.
It supports two execution strategies, each with verified and unverified implementations:

| Strategy | Execution rule | Verified implementation | Unverified implementation |
|---|---|---|---|
| Pessimistic | Declare accesses and wait for earlier tasks that access the same objects. | [`verified_rt/`](verified_rt/) | [`unverified_rt/`](unverified_rt/) |
| Optimistic | Record reads during speculation, then validate, retry if needed, and commit in input order. | [`verified_optimistic_rt/`](verified_optimistic_rt/) | [`unverified_rt/optimistic/`](unverified_rt/optimistic/) |

The repository also includes an unverified [Aptos Block-STM integration](docs/unverified-runtime.md#block-stm-transaction-interface).
The unverified implementations support testing and comparison; they have no Verus proof.

## Architecture

```text
framework/                 Shared models and proof components
verified_rt/               Pessimistic runtime, its proofs, and the pool wrapper both verified runtimes use
verified_optimistic_rt/     Optimistic runtime and its proofs
unverified_rt/             Unverified pessimistic, optimistic, and Block-STM runtimes
shared/                    Storage interfaces and worker pool
tests/                     Runtime tests and proof checks
benches/                   Runtime benchmarks
```

`lib.rs` is the Cargo entry point; `verify.rs` is the Verus entry point.
See [repository organization](docs/architecture.md) for the detailed file map.

## How Verification Works

The pessimistic runtime uses exclusive permits to order access to each object.
Every declared access advances the object's version, including read-only accesses.
For completed runs, Verus proves that every registered task completes and that the run returns the sequential outputs and stored values of the registration log.

The optimistic runtime validates recorded reads and commits transactions in input order.
A read is stale when an earlier commit in the same batch wrote its object; the runtime retries a transaction with a stale read.
Verus proves task completion and final values from committed writes.
It also proves that each committed read observed the value left by preceding commits.
Both runtimes take tasks that implement the `Task` trait, which pairs a specification with code that follows it.
For both runtimes, Verus proves that results and final values equal sequential execution of those specifications, in registration order for the pessimistic runtime and input order for the optimistic one.
One trusted trait, `DeterministicRuntime` in `framework/spec/runtime.rs`, states this result; `theorems.rs` names both implementations.
Both value proofs rest on the stated [task and faithful-storage assumptions](docs/task-semantics.md).

These guarantees apply to successful completed runs.
The trait also states liveness: under the [stated environment](docs/verus-tcb.md#liveness), every run reaches a step where `finish` has joined all tasks.

## Trust Boundary

Storage operations and scheduling rely on [trusted implementations](docs/verus-tcb.md).
Equality with sequential task results additionally requires deterministic task bodies and exclusive use of the supplied storage interface.
The [task contract](docs/task-semantics.md) states the full task and storage assumptions.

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
scripts/verus-test.sh   # Run verified runtime tests, rejection checks, mutation checks, and trusted-line checks
cargo test             # Test the unverified runtimes
```

Verification should report zero errors.
`scripts/verus-test.sh` runs independent Verus checks in parallel; set `VERUS_JOBS` to limit them (default: CPU count).
The rejection checks confirm that trusted contracts and spec definitions reject invalid uses.
The mutation checks reject omitted, substituted, or late store application.
The trusted-line checks count [trusted code](docs/verus-tcb.md#counting-trusted-lines) and fail when external code sits outside a trusted file.

### Benchmark

```bash
scripts/verus-bench.sh --help    # Verified pessimistic runtime throughput
scripts/verus-compare.sh --help  # Compare pessimistic, optimistic, and Block-STM runtimes
scripts/verus-compare.sh --requests 100000 --rates 50000,100000 --dists uniform,zipf-0.9
```

The comparison runs verified and unverified pessimistic and optimistic implementations, and Block-STM, by default.
It needs the Aptos submodule.
Use `--runtimes` to select implementations and `--epoch-sizes` to set optimistic epoch and Block-STM block sizes.
See [benchmark details](docs/architecture.md#tests-and-benchmarks) for workloads and timing.
