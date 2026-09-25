# Unverified Tokio runtime

`unverified_rt/` is a separate asynchronous implementation, compiled by Cargo.
It is also linked into the Verus-built comparison benchmark as an external module.
It is not covered by `TrustedVdcState::finish`.

The coordinator supplies each task's `(object, version)` accesses.
The `VersionedDependencyController` maps these to prior and successor notification slots.
A Tokio task waits for its predecessors, executes its async body, and notifies its successors.
Reads and writes use the same dependency rule.

This resembles the verified worker's ordering, but it does not carry linear access permits, completion proof tokens, or a checked controller log.
Its optional dependency-bypass flags are outside the verified theorem's scope.
The two runtimes share only the plain-Rust hasher in `shared/fxhash.rs`.

Run `cargo test` for this implementation's tests and `scripts/verus-compare.sh` for a benchmark using both actual runtimes.
See [the current proof scope](task-semantics.md) for the precise distinction between shared scheduling structure and a proved refinement.
