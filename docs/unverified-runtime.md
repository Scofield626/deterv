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
The concurrent scheduler and benchmark driver are not implemented yet.

Submit `(TaskID, transaction)` pairs in block order, using the existing `TaskID` type.
Implement `BlockStmExecutor<S>` with associated transaction, output, and error types, or use `executor_fn` for a repeatable closure.
The executor borrows a `ReadView<S>` and returns an `AttemptResult`: a typed output and ordered writes, or an attempt error.
Use `view.get(object)?` for reads and `AttemptError::Failed(error)` for fatal executor errors.
An application-level rejection can be a normal output with its own writes.
Tasks keep transaction-local state themselves; returned writes do not change reads within that attempt.

`execute_sequential(&store, &mut executor, &tasks)` runs the same interface without worker threads.
Later tasks read earlier writes through an overlay while the supplied `CommitStore` remains unchanged.
After every task succeeds, the runner applies each original write batch once in input order, including empty batches and duplicate keys.
Task IDs must be unique within the block; their numeric order does not determine execution order.
Errors before application leave the store unchanged; a panic in `store_apply` can leave partial effects.
The caller must prevent external store mutations, and executors must use the supplied reads and returned writes for all shared-state access.

The sequential runner requires cloneable store values but imposes no thread-safety bounds on transaction inputs or executor-local state.
Tests exercise both a synthetic closure and a fake VM with typed receipts and deletion markers; no Move dependency is required.
Run `cargo test --test block_stm_interface` for these interface and reference-runner tests.
