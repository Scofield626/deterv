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
`BlockStmRuntime` runs the v1 protocol on persistent workers; the `block_stm` example compares it with sequential execution.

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
`get` therefore returns `Result<Option<Value>, ReadError>`: a value, absence, or an unresolved dependency that requires a retry.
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

The v1 protocol core uses an ordered execution set and validation set, with per-transaction validation waves.
`BlockStmState` owns speculative versions and scheduling records; it does not implement `CommitStore`.
Its `TransactionState` records the current attempt, while the executor owns the typed transaction input.
A read version identifies an earlier block position and incarnation; it is distinct from application `TaskID` and per-object `SeqNum`.
A validation wave records a revalidation requirement after an earlier abort or newly introduced write.
Acceptance requires validation at or after the required wave and acceptance of all preceding transactions.
Accepted results still need physical application to `CommitStore` by the coordinator.
A failed validation marks old writes as estimates, advances the incarnation, and requires later transactions to validate again.
Read dependencies retain every observation, including repeated reads of one object.
Publication and wait registration share the state lock to prevent missed wakeups.
This port replaces Aptos's atomic scheduler cursors with ordered sets and performs validation under that lock.
It retains v1's speculative version selection and ordered acceptance, but does not claim upstream scheduler performance.

Construct `BlockStmRuntime::new(store, workers, factory)` with a nonzero worker count and an executor factory.
The factory creates one executor per worker on the caller; executors move to workers and retain their caches across blocks.
Construction warms every worker before returning.
`run_block(tasks)` returns ordered results, execution/validation/abort/dependency counters, and final-application time.
It waits for all worker jobs before applying accepted writes or returning a task or worker error.
A failed block disables further execution; duplicate input IDs are rejected without disabling the runtime.
Store-application panics can leave partial writes and also disable reuse.

The runtime reuses the existing shared worker pool and optimistic runtime's worker-error type.
The caller needs `Send` executors, outputs, and errors, and `Send + Sync` transaction inputs because workers share the block.
Store values need `Clone` and the existing `Send` bound; `Sync` is not required for values.
Callbacks must finish, including after a sibling fails; arbitrary synchronous user code cannot be forcibly cancelled.
Dependency waits release the worker to execute other ready transactions.
Even if a callback catches an unresolved-read error, its incomplete attempt is suspended instead of published.

Run `cargo test --test block_stm_conflicts` for generated workloads and controlled failure interleavings.
The tests compare accepted outputs, final values, and exact ordered application batches with an independent map.
Fixed seeds cover missing values, deletion markers, duplicate writes, repeated reads, and data-dependent read/write sets.
Core state tests separately force cascading invalidation, stale incarnations, and both sides of the dependency-wakeup race.

## Block-STM synthetic benchmark

Run a reproducible comparison with ordinary Cargo:

```sh
cargo run --release --example block_stm -- --workload uniform --workers 4 --tasks 1000 --objects 256 --seed 1 --rounds 5 --iterations 1000
```

Use `--help` for all options.
Workloads include disjoint transfers, uniform transfers, skewed transfers, a shared counter, data-dependent updates, and read-only transactions.
Disjoint transfers require at least two objects per task.
`--hot-percent` controls the share of skewed transfers that read and debit object zero; destinations remain distributed.
The transaction payload is a typed enum, and `SyntheticExecutor` implements the same trait intended for a future Move adapter.
This example does not execute Move bytecode.

Each CSV row reports one measured block, including latency, accepted transactions per second, execution/validation attempts, aborts, and dependency waits.
`application_ns` reports the v1 final-application phase; sequential rows leave this field empty because the reference runner does not expose phase timing.
Both full-block timers include application to `CommitStore`.
Generation, input preparation, store reset, worker startup, and correctness checks are outside the timers.
The driver excludes a warmup round, alternates runner order, and checks every output and final value against a direct map reference.
Both runners use identical transactions, initial values, and CPU-work iterations.
These measurements characterize this unverified port, including its shared state lock, rather than Aptos performance.

The protocol reference is Aptos [Block-STM v1 at `65ee1f0`](https://github.com/aptos-labs/aptos-core/blob/65ee1f0717bfdb941216e519ac1f0242251de2bc/aptos-move/block-executor/src/scheduler.rs).
The implementation adapts its version selection, estimates, revalidation, and ordered acceptance to DeterV interfaces.
