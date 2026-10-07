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

## Architecture

```text
framework/                 Models and shared verification code
  types.rs                 Object, version, and task types
  spec/                    Sequential reference model
    versions.rs            Version lookup and advancement
    sequential.rs          Task log, access counts, and sequential execution
  gsm.rs                   Object-version state machine
  permissions.rs           Exclusive access permits
  store.rs                 Store interface and task access checks
  commit.rs                Apply writes and advance versions
  refinement.rs            Prove final versions and completion match the model
verified_rt/               Async dependency runtime and its proofs
unverified_rt/             Unverified Tokio runtime
shared/                    Hasher used by both runtimes
tests/                     Runtime tests and proof checks
  support/                 Setup used by tests and benchmarks
benches/                   Benchmarks for both runtimes
  support/                 Workload generation, timing, and scheduling
```

`lib.rs` is the Cargo entry point; `verify.rs` is the Verus entry point.
See [repository organization](docs/architecture.md) for the detailed file map.

## How Verification Works

An access permit gives one task exclusive access to one object at a specific version.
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

### Local performance regression check

Run this check on the same idle Linux machine before and after a refactoring:

```bash
python3 scripts/perf-check.py baseline  # Save or explicitly replace the local baseline.
python3 scripts/perf-check.py check     # Compare the current code with that baseline.
```

The fixed uniform workload uses five distinct objects per request from a 10-million-object namespace.
It runs 200,000 requests with 16 workers, 50 µs of calibrated work, seed 7, and an offered rate of one million requests/s.
One warm-up pair is discarded, followed by six measured pairs with alternating runtime order.
Both runtimes receive identical requests and arrivals; checks reuse the baseline's spin iteration count.
Throughput includes task completion and worker shutdown, but excludes setup and workload generation.
Task bodies perform no store updates, so this measures scheduling and dependency costs rather than storage performance.

The check fails if median verified throughput or the median paired `verified / unverified` ratio falls by more than 5%.
This is a relative change in the ratio, not a percentage-point change in the throughput gap.
Each runtime's throughput and the paired ratios must stay within 5% of their respective medians.
Work calibration must stay within 5% of 50 µs.
Noisy runs, missing results, or incompatible baselines are inconclusive, never passing checks.
Exit codes are 0 for success, 1 for regression, and 2 for an inconclusive run or error.
Repeat unchanged-code checks to validate the default tolerance on your machine.
Use `--threshold` and `--max-noise` to adjust the regression and noise limits independently.

The script rebuilds optimized binaries and fixes affinity to the current CPU set.
Use `--cpus 0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15` to select a specific set of at least 16 CPUs.
Use the same set for baseline and check; choose CPUs with your machine's physical-core topology in mind.
CPU, host, kernel, affinity, toolchain, dependencies, and benchmark code must match the baseline.
Set `VERUS` as described above if the required version is not on `PATH`.

The baseline defaults to `target/perf/baseline.json`; `--baseline PATH` selects another location.
Raw rounds, logs, commit IDs, and machine details remain in timestamped directories under `target/perf/`.
The script never updates the baseline during a check.
Latency samples measure scheduled arrival to task-body completion and include growing queues at this offered rate.
They are diagnostic output, not a latency regression gate.
No GitHub CI job is required.

Run the regression-decision tests with `python3 -m unittest discover -s tests -p 'test_perf_check.py'`.
