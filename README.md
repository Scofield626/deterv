# DeterV

DeterV is a framework for verifying deterministic parallel execution with Verus.
It supports two strategies, each with a verified implementation and a plain Rust implementation for benchmarking.

- In **pessimistic execution**, tasks declare the objects they will access and wait for earlier tasks that use the same objects.
- In **optimistic execution**, tasks run speculatively. The runtime validates reads in input order and retries tasks that read stale values.

## Quick start

With rustup installed, run the Rust tests from the repository root. The default build uses the Aptos submodule.

```sh
git submodule update --init --depth 1
cargo test --locked
```

To skip the submodule, run `cargo test --locked --no-default-features`.

### Verify and test with Verus

Install [Verus 0.2026.10.04.426d8b0](https://github.com/verus-lang/verus/releases/tag/release/0.2026.10.04.426d8b0) and put `verus` on `PATH` or set `VERUS` to its absolute path.

```sh
scripts/verus-check.sh
scripts/verus-test.sh
```

The first script verifies the framework and both runtimes without the submodule.
The second runs the full suite and requires the submodule, GNU `patch`, and the Verus `line_count` tool.

## How verification works

For both verified runtimes, a successful parallel run produces the same task results and final stored values as running the tasks one at a time in the specified order.
The proofs assume deterministic tasks that access storage only through the supplied interface.
Under the [documented progress assumptions](docs/verus-tcb.md#liveness), every task in a finite log eventually commits and `finish` joins all jobs.

See the [documentation](docs/README.md) for the design and proofs, or the [benchmark guide](docs/architecture.md#tests-and-benchmarks) to compare runtimes.
