# Unverified Tokio runtime

`unverified_rt/` is a separate asynchronous implementation, compiled by Cargo.
It is also linked into the Verus-built comparison benchmark as an external module.
It is not covered by `VdcState::finish`.

The coordinator supplies each task's `(object, version)` accesses.
The `VersionedDependencyController` maps these to prior and successor notification slots.
A Tokio task waits for its predecessors, executes its async body, and notifies its successors.
Reads and writes use the same dependency rule.

This resembles the verified worker's ordering, but it does not carry linear permits, completion proof tokens, or a checked controller log.
Its optional dependency-bypass flags are outside the verified theorem's scope.
The two runtimes share only the plain-Rust hasher in `shared/fxhash.rs`.

Run `cargo test` for this implementation's tests and `scripts/verus-compare.sh` for a benchmark using both actual runtimes.
See [the current proof scope](task-semantics.md) for the precise distinction between shared scheduling structure and a proved refinement.

## Block-STM transaction interface

`unverified_rt::block_stm` provides typed task execution and a sequential reference runner for the v1 port.
The concurrent runtime uses the pinned Aptos v1 scheduler and version map.

Submit `(TaskID, transaction)` pairs in block order, using the existing `TaskID` type.
Implement `BlockStmExecutor<S>` with associated transaction, output, and error types, or use `executor_fn` for a repeatable closure.
The executor borrows a `BlockStmReadView<S>` and returns an `AttemptResult`: a typed output and ordered writes, or an attempt error.
Use `view.get(object)?` for reads and `AttemptError::Failed(error)` for fatal executor errors.
An application-level rejection can be a normal output with its own writes.
Tasks keep transaction-local state themselves; returned writes do not change reads within that attempt.

Both read views record dependencies, but their storage sources and read outcomes differ.
The epoch runtime's `optimistic::ReadView` reads the unchanged `CommitStore` during speculative execution; it does not copy a snapshot.
Each task buffers writes privately, and `get` returns `Option<Value>`.
After all speculative tasks finish, the epoch runtime processes them in order, reruns conflicting tasks against updated storage, and applies accepted writes.

`BlockStmReadView` lets the concurrent driver read published speculative versions while other transactions execute.
The driver selects the highest writer position before the reader, or the initial store value if no earlier version exists.
An invalidated writer leaves an unresolved estimate while it retries.
For example, if A publishes balance 20 and then aborts, B cannot use that rejected balance or treat it as absent.
`get` therefore waits for an unresolved dependency and resumes the same execution when its writer finishes.
It returns `Result<Option<Value>, ReadError>`: a value, absence, or an interrupted read if execution halts.
The public name identifies this Block-STM read contract.
The concurrent port keeps these versions separate from `CommitStore` and applies accepted writes only after the whole block succeeds.
The sequential runner uses only an overlay and never produces a dependency error; it does not implement multi-version storage.

`execute_sequential(&store, &mut executor, &tasks)` runs the same interface without worker threads.
Later tasks read earlier writes through an overlay while the supplied `CommitStore` remains unchanged.
After every task succeeds, the runner applies each original write batch once in input order, including empty batches and duplicate keys.
Task IDs must be unique within the block; their numeric order does not determine execution order.
Errors before application leave the store unchanged; a panic in `store_apply` can leave partial effects.
The caller must prevent external store mutations, and executors must use the supplied reads and returned writes for all shared-state access.

The sequential runner requires cloneable store values but imposes no thread-safety bounds on transaction inputs or executor-local state.
Tests exercise both a synthetic closure and a fake VM with typed receipts and deletion markers; no Move dependency is required.
Run `cargo test --test block_stm_interface` for these interface and reference-runner tests.

## Pinned Aptos source

The replacement v1 port uses Aptos commit `65ee1f0717bfdb941216e519ac1f0242251de2bc` through the `third_party/aptos-core` Git submodule.
Initialize it before building:

```sh
git submodule update --init --depth 1
```

`build.rs` checks every used source file against `unverified_rt/block_stm/aptos/upstream.sha256`.
It copies the scheduler, version map, dependency records, synchronization wrapper, and mutex into Cargo's build directory.
Only dependency import paths change in those production modules; the scheduler's transitions, locks, atomic orderings, waves, and wakeups remain upstream code.
Data-version types and the speculative-value trait are selected verbatim from their upstream files.
Move-dependent version-map tests are excluded; upstream scheduler and dependency tests remain available to the integration.
The pinned checkout retains the upstream copyright notices and [license](../third_party/aptos-core/LICENSE).
The DeterV adapter connects this source to the typed executor and `CommitStore` interfaces.

The `aptos-block-stm` Cargo feature compiles the pinned scheduler and version-map modules; it is enabled by default.
The crate uses Rust edition 2024 to match upstream's temporary-drop semantics.
Builds without this feature retain the sequential interface and do not require the Aptos checkout.
This also keeps direct Verus builds from importing the experimental engine.
The only unsafe code is the unchanged upstream `ExplicitSyncWrapper`, isolated behind the scheduler's commit-coordinator protocol.
A small error binding replaces Aptos's VM-status dependency with a fatal diagnostic string.
The version map includes shared v2 helpers, but the adapter uses only v1 entry points and does not enable pre-writes.

The typed data adapter uses upstream `VersionedData` for reads, estimates, replacement writes, and removal of obsolete writes.
It follows the ordinary-resource path in `executor.rs::execute` and the version comparison used for v1 full-value reads.
Read sets and outputs use per-transaction padded mutex slots, as in `TxnLastInputOutput`.
The adapter caches repeated reads within an attempt and waits on the upstream dependency condition variable inside the same execution.
It coalesces duplicate keys for the version map, while retaining the original ordered batch for `CommitStore`.
Values need `Clone + PartialEq + Send + Sync`, matching immutable shared values and upstream equality checks.
The typed KV interface has no serialized-size or Move-metadata operations; byte-size accounting reports zero, and metadata entry points are not used.
Project-owned internal tests live under `tests/support/`; they do not make scheduler internals part of the public API.

The worker dispatch follows v1 `executor.rs::worker_loop` and `update_on_validation`.
It runs the upstream execution, validation, retry, and wakeup tasks, and uses the upstream armed commit-coordinator lock.
Only the winner of `try_abort` marks estimates and calls `finish_abort`; successful validation arms commit coordination.
The adapter retains accepted output batches for final `CommitStore` application instead of applying Aptos gas limits, epilogue transactions, or Move materialization.
It does not provide resource-group, module-cache, aggregator, or delayed-field operations; those require a later Move adapter.

`BlockStmRuntime::new(store, workers, factory)` warms persistent workers and creates one typed executor per worker.
`run_block(Vec<(TaskID, Transaction)>)` returns `BlockStmOutput` with ordered results, execution statistics, and `store_apply_time` for the final store-write phase.
The runtime uses upstream logical commit coordination, then applies each accepted batch once in input order after all workers succeed.
Empty blocks succeed without constructing an upstream scheduler; duplicate IDs are rejected before execution.
A callback error or panic halts the upstream scheduler, wakes blocked readers, and drains workers before returning.
It leaves the store unchanged and disables runtime reuse; a later `store_apply` panic can leave partial effects.
This adapter is unverified and supports full-value KV workloads, including typed synthetic and fake-VM transactions.
The separate Move example below maps ordinary Move resources to this interface.

Run `cargo test --test block_stm_conflicts` for generated blocks and controlled concurrency tests.
They compare receipts, final values, and the exact application trace with an independent sequential map at one, two, and four workers.
Cases cover absent reads, deletion markers, blind writes, repeated reads, duplicate keys, changing write sets, failure draining, and application panics.

## Aptos v1 synthetic benchmark

```sh
cargo run --release --example block_stm -- --workload uniform --workers 4 --tasks 1000 --objects 2048 --rounds 5 --seed 1
```

Choose `disjoint`, `uniform`, `skewed`, `counter`, `dynamic`, or `readers` with `--workload`.
`--hot-percent` controls skew, and `--iterations` controls deterministic computation per attempt.
The same typed transactions run sequentially and through the pinned Aptos v1 scheduler and version map.
Each run checks accepted outputs and final values against a sequential map outside the timed interval.
CSV rows include block latency, accepted transactions per second, executions, validations, aborts, dependency waits, and `store_apply_ns` for the final store-write phase.
The measurement includes `run_block` and final `CommitStore` application; generation, store reset, worker startup, and result checks are excluded.
One warmup round is discarded, and runner order alternates between samples.
These synthetic workloads exercise the unverified adapter; they are not Move transactions or a full Aptos node benchmark.

## Move transactions and benchmark

`examples/move` is a separate Cargo workspace using the compiler and Move VM from the pinned Aptos checkout.
It compiles `bench.move`, generates typed entry-function calls with BCS arguments, and executes real Move bytecode through `BlockStmExecutor`.
Move dependencies do not enter the root crate's normal build.

```sh
git submodule update --init third_party/aptos-core
cargo run --release --locked --manifest-path examples/move/Cargo.toml -- --workload uniform --workers 4 --tasks 1000 --objects 1000 --iterations 100 --rounds 3 --seed 1
cargo test --locked --manifest-path examples/move/Cargo.toml
cargo clippy --locked --manifest-path examples/move/Cargo.toml --all-targets -- -D warnings
```

Choose `disjoint`, `uniform`, `skewed`, or `counter` with `--workload`.
Each transaction increments a Move resource by `iterations + 1`; the loop runs inside the VM.
Disjoint transactions require at least one object per transaction; skewed transactions choose one hot object about 90% of the time.
The seed reproduces transaction generation.
CSV rows report elapsed time, final store-application time, and Block-STM execution, validation, abort, and dependency-wait counts.
Sequential rows leave `store_apply_ns` empty because that runner does not measure the phase separately.
Compilation, generation, reset, worker startup, input cloning, and result checks are outside the timed interval.
One warmup round is discarded, worker-local code caches persist, and runner order alternates between samples.
Each round checks statuses and resource effects against sequential Move execution, then checks both final states against an independent counter calculation.

The resource resolver sends every shared resource read through `BlockStmReadView`.
A collision-free registry assigns object IDs to full `(address, StructTag)` keys, including previously absent resources.
Each attempt starts with a fresh Move resource cache; only immutable module code is cached across attempts.
Successful execution returns resource creations, updates, and deletions for ordered store application.
A Move rejection returns its status with no writes, while retaining its tracked reads for validation.
VM invariant failures stop the block; interrupted dependency reads remain DeterV errors.
Tests cover generated workloads, creation, deletion, abort rollback, malformed arguments, and reuse across blocks at one, two, and four workers.

This is an unverified, unmetered Move invocation adapter for trusted benchmark inputs, including caller-supplied signer arguments.
It does not authenticate signed Aptos transactions or run Aptos validation, fees, or epilogues.
Modules remain immutable, and no native functions are registered.
Framework natives, events, tables, resource groups, aggregators, delayed fields, and module publication require further integration.
