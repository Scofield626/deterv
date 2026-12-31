# Unverified runtimes

[`lib.rs`](../lib.rs) exposes three Rust implementations under `deterv::unverified`.
The comparison and TPC-C benchmarks link them through Cargo.
The [Verus theorems](../theorems.rs) cover the separate implementations under [`verified/`](../verified/).
The runtimes share [storage traits](../shared/commit_store.rs), a [hasher](../shared/fxhash.rs), and [worker pool code](../shared/worker_pool.rs).

## Pessimistic execution

[`unverified::pes`](../unverified/pes/) exposes `VersionedDependencyController` and `spawn_task`.
The coordinator supplies each task's `(object, version)` accesses.
It registers consecutive versions in order with a [controller](../unverified/pes/vdc.rs) that keeps one pending notification per object.
Each [Tokio task](../unverified/pes/task.rs) waits for its predecessors, executes its async body, and notifies its successors on normal completion.
Reads and writes use the same dependency rule.
Run `cargo test --test pes` for the [pessimistic tests](../tests/unverified/pes.rs).

## Optimistic execution

[`unverified::opt`](../unverified/opt/) speculates against a shared `OptimisticCommitStore`.
Each `ReadView::get` records a dependency, including when an object is absent.
The coordinator validates transactions in input order and reruns stale ones against the committed prefix.
At epoch end it merges the accepted writes into the shared store.
Run `cargo test --test opt` for the [optimistic tests](../tests/unverified/opt.rs).

## Block-STM transaction interface

[`unverified::block_stm`](../unverified/block_stm/) provides typed task execution and a sequential reference runner for the v1 port.
The concurrent runtime uses the pinned Aptos v1 scheduler and version map.

Submit `(TaskID, transaction)` pairs in block order, using the existing `TaskID` type.
Implement `BlockStmExecutor<S>` with associated transaction, output, and error types, or use `executor_fn` for a repeatable closure.
The executor borrows a `BlockStmReadView<S>` and returns an `AttemptResult`: a typed output and ordered writes, or an attempt error.
Use `view.get(object)?` for reads and `AttemptError::Failed(error)` for fatal executor errors.
An application-level rejection can be a normal output with its own writes.
Tasks keep transaction-local state themselves; returned writes do not change reads within that attempt.

Both read views record dependencies, but their storage sources and read outcomes differ.
The epoch runtime's `opt::ReadView` reads the unchanged `OptimisticCommitStore` during speculative execution; it does not copy a snapshot.
Each task buffers writes privately, and `get` returns `Option<Value>`.
As speculative tasks finish, the epoch runtime processes them in order and applies accepted writes to an epoch-local committed store.
It reruns conflicting tasks on the calling thread, reading the epoch-local committed store before the store, and merges it into the store when the epoch ends.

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

`build.rs` checks every used source file against `unverified/block_stm/aptos/upstream.sha256`.
It copies the scheduler, version map, dependency records, synchronization wrapper, and mutex into Cargo's build directory.
Only dependency import paths change in those production modules; the scheduler's transitions, locks, atomic orderings, waves, and wakeups remain upstream code.
Data-version types and the speculative-value trait are selected verbatim from their upstream files.
Move-dependent version-map tests are excluded; upstream scheduler and dependency tests remain available to the integration.
The pinned checkout retains the upstream copyright notices and [license](https://github.com/aptos-labs/aptos-core/blob/65ee1f0717bfdb941216e519ac1f0242251de2bc/LICENSE).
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
Project-owned internal tests live under [`tests/unverified/block_stm/`](../tests/unverified/block_stm/). They exercise the scheduler through internal helpers.

The worker dispatch follows v1 `executor.rs::worker_loop` and `update_on_validation`.
It runs the upstream execution, validation, retry, and wakeup tasks, and uses the upstream armed commit-coordinator lock.
Only the winner of `try_abort` marks estimates and calls `finish_abort`; successful validation arms commit coordination.
The adapter retains accepted output batches for final `CommitStore` application instead of applying Aptos gas limits, epilogue transactions, or Move materialization.
It does not provide resource-group, module-cache, aggregator, or delayed-field operations; those require a later Move adapter.

`BlockStmRuntime::new(store, workers, factory)` warms persistent workers and creates one typed executor per worker.
`run_block(Vec<(TaskID, Transaction)>)` returns `BlockStmOutput` with ordered results, execution statistics, and `store_apply_time` for the final store-write phase.
The runtime uses upstream logical commit coordination, then applies each accepted batch once in input order after all workers succeed.
Like Aptos's `DEFAULT_DROPPER`, one background thread frees each successful block's version map and read sets off the caller's thread.
Empty blocks succeed without constructing an upstream scheduler; duplicate IDs are rejected before execution.
A callback error or panic halts the upstream scheduler, wakes blocked readers, and drains workers before returning.
It leaves the store unchanged and disables runtime reuse; a later `store_apply` panic can leave partial effects.
This adapter is unverified and supports full-value KV workloads, including typed synthetic and fake-VM transactions.
The [Move workload](#move-transactions-and-benchmark) maps ordinary Move resources to this interface.

Run `cargo test --test block_stm_conflicts` for generated blocks and controlled concurrency tests.
They compare receipts, final values, and the exact application trace with an independent sequential map at one, two, and four workers.
Cases cover absent reads, deletion markers, blind writes, repeated reads, duplicate keys, changing write sets, failure draining, and application panics.

## Block-STM workloads

Both workloads in [`unverified/block_stm/workloads/`](../unverified/block_stm/workloads/) run the Block-STM integration and check it against sequential execution.
They require the [pinned Aptos source](#pinned-aptos-source). Run the commands below from the repository root.

### Aptos v1 synthetic benchmark

The [synthetic driver](../unverified/block_stm/workloads/synthetic/main.rs) measures both Block-STM and sequential execution.

```sh
cargo run --release --locked --bin block_stm -- --workload uniform --workers 4 --tasks 1000 --objects 2048 --rounds 5 --seed 1
```

Choose `disjoint`, `uniform`, `skewed`, `counter`, `dynamic`, or `readers` with `--workload`.
`--hot-percent` controls skew, and `--iterations` controls deterministic computation per attempt.
The same typed transactions run sequentially and through the pinned Aptos v1 scheduler and version map.
Each run checks accepted outputs and final values against a sequential map outside the timed interval.
CSV rows include block latency, accepted transactions per second, executions, validations, aborts, dependency waits, and `store_apply_ns` for the final store-write phase.
The measurement includes `run_block` and final `CommitStore` application; generation, store reset, worker startup, and result checks are excluded.
One warmup round is discarded, and runner order alternates between samples.
These synthetic workloads exercise the unverified adapter; they are not Move transactions or a full Aptos node benchmark.

### Move transactions and benchmark

The [Move driver](../unverified/block_stm/workloads/move/src/main.rs) compiles [`bench.move`](../unverified/block_stm/workloads/move/bench.move) and calls the pinned Move VM through `BlockStmExecutor`.
Its separate Cargo workspace keeps Move dependencies out of the root build.

```sh
manifest=unverified/block_stm/workloads/move/Cargo.toml
cargo run --release --locked --manifest-path "$manifest" -- --workers 4 --tasks 1000 --objects 100
cargo test --locked --manifest-path "$manifest"
cargo clippy --locked --manifest-path "$manifest" --all-targets -- -D warnings
```

The workload creates `objects` counters in Move, then generates `tasks` increments distributed across their addresses.
Use `--objects 1` for a shared counter or `--objects 1000 --tasks 1000` for independent increments.
It checks statuses, effects, and final resources against sequential Move execution and prints one CSV timing row.
The timed block includes resource creation, code loading, and store application; compilation, generation, worker startup, and checks are excluded.
This is a single-block smoke measurement without warmup or repeated sampling.

The adapter tracks resource reads through DeterV, starts each attempt with fresh resource state, and returns VM writes for ordered application.
Rejected Move calls discard their writes; the focused test covers creation, deletion, abort rollback, and reuse across blocks.
Execution is unmetered, modules are immutable, and arguments (including signers) come from the trusted caller.
Signed Aptos transactions and native framework operations are outside this workload's scope.
