# DeterV

DeterV uses [Verus](https://github.com/verus-lang/verus) to check deterministic concurrent execution.
Given a fixed order of tasks, DeterV compares a parallel run with a [sequential execution](framework/spec/sequential.rs) of the same log.

## Runtimes

Each strategy has a Verus implementation and a plain Rust implementation for testing and benchmarking.
The same directory names appear in both trees.

| Strategy | How execution is ordered | Verus | Rust |
| --- | --- | --- | --- |
| Pessimistic (`pes`) | Tasks declare their objects and wait for earlier accesses to those objects. | [`verified/pes/`](verified/pes/) | [`unverified/pes/`](unverified/pes/) |
| Optimistic (`opt`) | Tasks record reads during speculation. The coordinator validates them, retries stale tasks, and commits in input order. | [`verified/opt/`](verified/opt/) | [`unverified/opt/`](unverified/opt/) |

[`unverified/block_stm/`](unverified/block_stm/) adds a sequential reference runner and an [Aptos Block-STM integration](docs/unverified-runtime.md#block-stm-transaction-interface).

[`lib.rs`](lib.rs) exposes the Rust runtimes under `deterv::unverified` and the network components under `deterv::distributed`.
[`verify.rs`](verify.rs) loads the [framework](framework/), both [verified runtimes](verified/), and the [top-level theorems](theorems.rs).
The [repository guide](docs/architecture.md) maps the modules, tests, and benchmarks.

## Quick start

The repository pins Rust 1.98.1 with [`rust-toolchain.toml`](rust-toolchain.toml).
With rustup installed, run the Rust tests from the repository root.
The default build needs the pinned Aptos submodule.

```sh
git submodule update --init --depth 1
cargo test --locked
```

To run without the submodule, use `cargo test --locked --no-default-features`.
This includes both Rust strategies and the sequential Block-STM interface.

### Verify and test with Verus

Install [Verus 0.2026.10.04.426d8b0](https://github.com/verus-lang/verus/releases/tag/release/0.2026.10.04.426d8b0).
Put `verus` on `PATH` or set `VERUS` to its executable's absolute path.
The scripts use Bash. The full suite also needs GNU `patch`, the Verus `line_count` tool, and the Aptos submodule.

```sh
scripts/verus-check.sh
scripts/verus-test.sh
```

The first command verifies the framework and both runtimes. It works without the submodule.
The second runs smoke tests, short comparison and TPC-C benchmarks, and [trusted-line checks](docs/verus-tcb.md#counting-trusted-lines).
It also checks that invalid callers and deliberate code mutations fail at the expected proof obligations.
Set `VERUS_JOBS` to limit parallel checks. The default is the CPU count.

### Run benchmarks

```sh
scripts/verus-bench.sh --help
scripts/verus-compare.sh --requests 10000 --rates 50000 --dists uniform
scripts/verus-tpcc.sh --help
```

The comparison runs all four implementations and Block-STM by default.
The comparison and TPC-C scripts require the Aptos submodule.
See [tests and benchmarks](docs/architecture.md#tests-and-benchmarks) for runtime selection, workloads, and timing.

## How verification works

Both runtimes take tasks that implement [`Task`](framework/spec/task.rs), which pairs a specification with code that follows it.
[`DeterministicRuntime`](framework/spec/runtime.rs) states the shared result.
For successful completed runs, Verus proves that task outputs and final stored values agree with sequential execution of those specifications.

- **Pessimistic execution** uses exclusive permits to order access to each object. Every declared access advances its object's version, including read-only accesses. The proof follows registration order.
- **Optimistic execution** validates reads and commits in input order. A transaction retries if an earlier commit in its batch wrote an object it read. The proof shows that each committed read observed the value left by preceding commits.

The trait also states liveness. Under the [specified environment assumptions](docs/verus-tcb.md#liveness), every run reaches a step where `finish` has joined all tasks.

The proofs rely on [trusted storage and scheduling operations](docs/verus-tcb.md).
Agreement with sequential results also requires deterministic task bodies and exclusive use of the supplied storage interface.
The [task contract](docs/task-semantics.md) lists these assumptions.
The Cargo implementations have no Verus proof.

## Further reading

- [Design](docs/design.md) explains permits, task execution, and refinement.
- [Refinement plan](docs/refinement-plan.md) describes the proof scope and implementation stages.
- [Unverified runtimes](docs/unverified-runtime.md) covers the Rust APIs, Block-STM, and the Move example.
- [Documentation index](docs/README.md) lists contributor guides, reference material, and historical notes.
